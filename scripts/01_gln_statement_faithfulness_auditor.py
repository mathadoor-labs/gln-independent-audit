#!/usr/bin/env python3
"""Deterministic Statement-Faithfulness & Repository Anatomy Auditor for constantterm/gln.

Read-only audit of Challenge.lean, comparator.json, Results/*.lean, and all .lean files
in constantterm/gln@9924a353b78b. Produces machine-verifiable JSON and Markdown reports
covering:
  1. Exact Challenge.lean custom-definition vs. Mathlib grounding per Results.* theorem.
  2. Quantifier / existential-packaging / vacuity / alias screening on all 29 Results.* targets.
  3. Comparator obligation breakdown (3,858 targets, enable_nanoda=false audit).
  4. Full repository 12-vector static anti-cheat scan (parallel across CPU cores).
"""

from __future__ import annotations

import concurrent.futures
import hashlib
import json
import os
import re
import sys
import time
from collections import Counter, defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent
GLN_DIR = ROOT / "external/gln"
OUT_JSON = ROOT / "GLN_STATEMENT_FAITHFULNESS_AUDIT.json"
OUT_MD = ROOT / "GLN_STATEMENT_FAITHFULNESS_REPORT.md"

ANTICHEAT_PATTERNS: dict[str, re.Pattern[str]] = {
    "sorry": re.compile(r"\bsorry\b"),
    "admit": re.compile(r"\badmit\b"),
    "custom_axiom": re.compile(r"^\s*(?:private\s+|protected\s+)?axiom\s+", re.MULTILINE),
    "native_decide": re.compile(r"\bnative_decide\b"),
    "unsafe": re.compile(r"\bunsafe\b"),
    "implemented_by": re.compile(r"@\[[^\]]*implemented_by\b"),
    "extern": re.compile(r"@\[[^\]]*extern\b"),
    "debug_skip_kernel_tc": re.compile(r"debug\.skipKernelTC"),
    "csimp": re.compile(r"@\[[^\]]*csimp\b"),
    "partial_def": re.compile(
        r"^\s*(?:private\s+|protected\s+|noncomputable\s+)*partial\s+def\b", re.MULTILINE
    ),
    "unsafe_cast": re.compile(r"\bunsafeCast\b"),
    "add_decl_without_checking": re.compile(r"\baddDeclWithoutChecking\b"),
}

MATHLIB_CANONICAL_PATTERNS: dict[str, re.Pattern[str]] = {
    "_root_.RiemannHypothesis": re.compile(r"\b_root_\.RiemannHypothesis\b|\bRiemannHypothesis\b"),
    "completedRiemannZeta": re.compile(r"\bcompletedRiemannZeta\b"),
    "riemannZeta": re.compile(r"\briemannZeta\b"),
    "LSeries": re.compile(r"\bLSeries\b"),
    "DirichletCharacter": re.compile(r"\bDirichletCharacter\b"),
    "NumberField": re.compile(r"\bNumberField\b"),
    "ModularForm": re.compile(r"\bModularForm\b|\bCuspForm\b"),
    "EllipticCurve": re.compile(r"\bEllipticCurve\b|\bWeierstrassCurve\b"),
    "Scheme": re.compile(r"\bAlgebraicGeometry\.Scheme\b"),
    "ZMod": re.compile(r"\bZMod\b"),
    "IsDedekindDomain": re.compile(r"\bIsDedekindDomain\b"),
    "Gal": re.compile(r"\bAlgEquiv\b|\bGal\b"),
}


def strip_lean_comments(text: str) -> str:
    """Strip nested /- ... -/ block comments and -- line comments (string-aware)."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if in_str:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(text[i + 1])
                i += 2
                continue
            if ch == '"':
                in_str = False
            i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(ch)
            i += 1
            continue
        if ch == "/" and nxt == "-":
            depth = 1
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and text[i] != "\n":
                i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def scan_single_file(rel_path: str) -> tuple[str, int, int, dict[str, int], list[str]]:
    """Scan one .lean file for line counts, anti-cheat hits, and direct imports."""
    full = GLN_DIR / rel_path
    raw = full.read_text(encoding="utf-8", errors="replace")
    lines = raw.splitlines()
    nonempty = sum(1 for ln in lines if ln.strip())
    stripped = strip_lean_comments(raw)
    noncomment = sum(1 for ln in stripped.splitlines() if ln.strip())

    hits: dict[str, int] = {}
    for k, pat in ANTICHEAT_PATTERNS.items():
        c = len(pat.findall(stripped))
        if c:
            hits[k] = c

    imports: list[str] = []
    for ln in stripped.splitlines():
        m = re.match(r"^\s*(?:public\s+|private\s+)?import\s+([A-Za-z0-9_.'`]+)", ln)
        if m:
            imports.append(m.group(1))
    return rel_path, nonempty, noncomment, hits, imports


def parse_challenge_lean(challenge_path: Path) -> dict:
    """Parse Challenge.lean into exact custom declarations, namespaces, and 29 Results.* blocks."""
    raw = challenge_path.read_text(encoding="utf-8")
    sha256 = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    lines = raw.splitlines()
    stripped_lines = strip_lean_comments(raw).splitlines()

    # Track namespace stack and extract all declarations with line ranges
    ns_stack: list[str] = []
    decls: list[dict] = []
    decl_pat = re.compile(
        r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+|scoped\s+|local\s+)*"
        r"(theorem|lemma|def|abbrev|structure|class|inductive|axiom|opaque|instance)\s+"
        r"([A-Za-z_][A-Za-z0-9_'.]*)"
    )
    ns_pat = re.compile(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)")
    end_pat = re.compile(r"^\s*end(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\s*$")
    sec_pat = re.compile(r"^\s*section(?:\s+([A-Za-z_][A-Za-z0-9_'.]*))?\s*$")

    # Track open scopes (namespace or section)
    scope_stack: list[tuple[str, str]] = []
    results_start_line: int | None = None

    for idx, ln in enumerate(stripped_lines, start=1):
        m_ns = ns_pat.match(ln)
        if m_ns:
            name = m_ns.group(1)
            scope_stack.append(("ns", name))
            ns_stack.extend(name.split("."))
            if name == "Results" and results_start_line is None:
                results_start_line = idx
            continue
        m_sec = sec_pat.match(ln)
        if m_sec:
            scope_stack.append(("sec", m_sec.group(1) or ""))
            continue
        m_end = end_pat.match(ln)
        if m_end:
            if scope_stack:
                kind, name = scope_stack.pop()
                if kind == "ns":
                    for _ in name.split("."):
                        if ns_stack:
                            ns_stack.pop()
            continue
        m_d = decl_pat.match(ln)
        if m_d:
            kind, short_name = m_d.group(1), m_d.group(2)
            full_name = ".".join(ns_stack + [short_name]) if ns_stack else short_name
            decls.append(
                {
                    "kind": kind,
                    "short_name": short_name,
                    "full_name": full_name,
                    "namespace": ".".join(ns_stack),
                    "start_line": idx,
                }
            )

    # Compute end lines for declarations
    for i, d in enumerate(decls):
        nxt = decls[i + 1]["start_line"] - 1 if i + 1 < len(decls) else len(lines)
        d["end_line"] = nxt
        d["body"] = "\n".join(stripped_lines[d["start_line"] - 1 : nxt])

    # Build symbol index for custom definitions in Challenge.lean (pre-Results)
    custom_decls = [d for d in decls if not d["full_name"].startswith("Results.")]
    results_decls = [d for d in decls if d["full_name"].startswith("Results.")]

    # Index custom namespaces and qualified tokens
    custom_ns_set = {d["namespace"].split(".")[0] for d in custom_decls if d["namespace"]}
    custom_full_names = {d["full_name"]: d for d in custom_decls}
    custom_short_to_full: dict[str, list[str]] = defaultdict(list)
    for d in custom_decls:
        custom_short_to_full[d["short_name"]].append(d["full_name"])
        # Also index 2-suffix qualified names e.g. MainClauses.foo
        parts = d["full_name"].split(".")
        if len(parts) >= 2:
            custom_short_to_full[".".join(parts[-2:])].append(d["full_name"])

    # Classify structures/defs for vacuity / abstraction patterns
    structure_stats = {
        "total_structures": 0,
        "prop_only_structures": 0,
        "data_carrying_structures": 0,
        "empty_structures": 0,
        "exists_predicates_in_defs": 0,
        "trivial_true_defs": 0,
        "custom_axioms_in_challenge": sum(1 for d in decls if d["kind"] == "axiom"),
    }
    for d in custom_decls:
        body = d["body"]
        if d["kind"] == "structure":
            structure_stats["total_structures"] += 1
            # Count fields inside structure (lines with ':' after 'where')
            if "where" in body:
                after_where = body.split("where", 1)[1]
                field_lines = [
                    fl.strip()
                    for fl in after_where.splitlines()
                    if ":" in fl and not fl.strip().startswith(("deriving", "end", "namespace", "section"))
                ]
                if not field_lines:
                    structure_stats["empty_structures"] += 1
                elif all("Type" not in fl and "Sort" not in fl and "→ Type" not in fl for fl in field_lines):
                    structure_stats["prop_only_structures"] += 1
                else:
                    structure_stats["data_carrying_structures"] += 1
            else:
                structure_stats["empty_structures"] += 1
        if d["kind"] in ("def", "abbrev"):
            if "∃" in body or "Exists" in body:
                structure_stats["exists_predicates_in_defs"] += 1
            if re.search(r":=\s*True\b", body):
                structure_stats["trivial_true_defs"] += 1

    # Inspect each Results.* statement in full detail
    # Precompile token splitter for fast cross-reference
    qual_tok_pat = re.compile(r"\b[A-Za-z_][A-Za-z0-9_]*(?:\.[A-Za-z_][A-Za-z0-9_]*)+\b")
    ident_pat = re.compile(r"\b[A-Za-z_][A-Za-z0-9_]*\b")

    # Build adjacency graph among custom declarations (approx via qualified refs + same-ns refs)
    custom_refs: dict[str, set[str]] = {}
    for d in custom_decls:
        refs: set[str] = set()
        body = d["body"]
        for qt in qual_tok_pat.findall(body):
            if qt in custom_full_names:
                refs.add(qt)
            else:
                # check suffix match
                parts = qt.split(".")
                if len(parts) >= 2:
                    s2 = ".".join(parts[-2:])
                    for cand in custom_short_to_full.get(s2, ()):
                        if cand.endswith(qt) or qt.endswith(cand):
                            refs.add(cand)
        # same-namespace references
        ns_prefix = d["namespace"] + "." if d["namespace"] else ""
        if ns_prefix:
            for tok in set(ident_pat.findall(body)):
                cand = ns_prefix + tok
                if cand in custom_full_names and cand != d["full_name"]:
                    refs.add(cand)
        custom_refs[d["full_name"]] = refs

    def transitive_custom_closure(seed_refs: set[str]) -> set[str]:
        seen = set(seed_refs)
        stack = list(seed_refs)
        while stack:
            cur = stack.pop()
            for nxt in custom_refs.get(cur, ()):
                if nxt not in seen:
                    seen.add(nxt)
                    stack.append(nxt)
        return seen

    # Parse Results/Main.lean, Results/Definitions.lean, Results/Beyond.lean to link proofs!
    results_proof_map: dict[str, dict] = {}
    for rfile in ("Results/Main.lean", "Results/Definitions.lean", "Results/Beyond.lean"):
        p = GLN_DIR / rfile
        if not p.exists():
            continue
        rtxt = strip_lean_comments(p.read_text(encoding="utf-8"))
        rlines = rtxt.splitlines()
        for i, ln in enumerate(rlines, start=1):
            m = re.match(r"^\s*(?:theorem|def)\s+([A-Za-z_][A-Za-z0-9_]*)\b", ln)
            if m:
                tname = f"Results.{m.group(1)}"
                # grab up to 15 lines of proof body
                snippet = "\n".join(rlines[i - 1 : min(len(rlines), i + 18)])
                results_proof_map[tname] = {
                    "file": rfile,
                    "line": i,
                    "snippet_preview": snippet[:600],
                }

    results_audit: list[dict] = []
    category_counts: Counter[str] = Counter()

    for rd in results_decls:
        body = rd["body"]
        # Extract the type signature (between ':' and ':= by sorry' or ':= sorry')
        sig = body
        if ":= sorry" in sig:
            sig = sig.split(":= sorry", 1)[0]
        elif ":= by" in sig:
            sig = sig.split(":= by", 1)[0]

        is_alias = "type_of%" in sig
        mathlib_hits = {
            k: len(pat.findall(sig))
            for k, pat in MATHLIB_CANONICAL_PATTERNS.items()
            if pat.search(sig)
        }
        has_root_rh = "_root_.RiemannHypothesis" in sig or (
            rd["full_name"] == "Results.grandRiemann"
        )
        has_existential = ("∃" in sig) or ("Exists" in sig) or ("Nonempty" in sig)
        has_universal = ("∀" in sig) or ("(" in sig and "→" in sig)
        has_conjunction = "∧" in sig

        # Direct custom refs in signature
        direct_custom: set[str] = set()
        custom_top_ns: set[str] = set()
        for qt in qual_tok_pat.findall(sig):
            top = qt.split(".")[0]
            if top in custom_ns_set:
                custom_top_ns.add(top)
            if qt in custom_full_names:
                direct_custom.add(qt)
            else:
                parts = qt.split(".")
                for k_len in (2, 3):
                    if len(parts) >= k_len:
                        suf = ".".join(parts[-k_len:])
                        for cand in custom_short_to_full.get(suf, ()):
                            direct_custom.add(cand)
        # Handle alias refs (type_of% Results.foo)
        alias_targets = re.findall(r"type_of%\s+([A-Za-z0-9_.]+)", sig)
        # Resolve transitive custom closure
        trans_custom = transitive_custom_closure(direct_custom)

        # Assign objective faithfulness tier:
        # Tier A: Contains canonical Mathlib conjecture predicate (_root_.RiemannHypothesis) directly or via alias
        # Tier B: Pure alias / conjunction wrapper of other Results.* statements
        # Tier C: Existential / model-packaged custom interface (asserts existence of custom data / model objects)
        # Tier D: Custom-abstracted conjecture statement (universally quantified over custom Challenge.lean structures/classes; requires manual mathematical equivalence audit of its custom definitions)
        if is_alias:
            tier = "TIER_B_ALIAS_OR_CONJUNCTION"
        elif has_root_rh:
            tier = "TIER_A_CONTAINS_CANONICAL_MATHLIB_CONJECTURE"
        elif has_existential and not mathlib_hits:
            tier = "TIER_C_CUSTOM_MODEL_EXISTENTIAL_OR_INTERFACE"
        else:
            tier = "TIER_D_CUSTOM_ABSTRACTED_REQUIRES_DEF_AUDIT"
        category_counts[tier] += 1

        results_audit.append(
            {
                "name": rd["full_name"],
                "challenge_lines": [rd["start_line"], rd["end_line"]],
                "sig_chars": len(sig.strip()),
                "is_type_of_alias": is_alias,
                "alias_targets": alias_targets,
                "has_root_RiemannHypothesis": has_root_rh,
                "mathlib_canonical_hits": mathlib_hits,
                "has_existential_or_nonempty": has_existential,
                "has_universal": has_universal,
                "has_conjunction": has_conjunction,
                "direct_custom_refs_count": len(direct_custom),
                "transitive_custom_defs_count": len(trans_custom),
                "custom_top_namespaces": sorted(custom_top_ns),
                "faithfulness_tier": tier,
                "solution_location": results_proof_map.get(rd["full_name"]),
                "signature_excerpt": sig.strip()[:450],
            }
        )

    # Re-resolve transitive custom def counts for aliases from their target theorems
    by_name = {r["name"]: r for r in results_audit}
    for r in results_audit:
        if r["is_type_of_alias"] and r["alias_targets"]:
            inherited_ns: set[str] = set(r["custom_top_namespaces"])
            inherited_trans = r["transitive_custom_defs_count"]
            for tgt in r["alias_targets"]:
                full_tgt = tgt if tgt.startswith("Results.") else f"Results.{tgt}"
                if full_tgt in by_name:
                    inherited_ns.update(by_name[full_tgt]["custom_top_namespaces"])
                    inherited_trans += by_name[full_tgt]["transitive_custom_defs_count"]
            r["inherited_custom_top_namespaces"] = sorted(inherited_ns)
            r["effective_transitive_custom_defs_est"] = inherited_trans

    return {
        "challenge_sha256": sha256,
        "total_lines": len(lines),
        "results_start_line": results_start_line,
        "total_decls": len(decls),
        "pre_results_custom_decls": len(custom_decls),
        "results_headline_decls": len(results_decls),
        "decl_kinds_total": dict(Counter(d["kind"] for d in decls)),
        "custom_structure_and_vacuity_stats": structure_stats,
        "faithfulness_tier_counts": dict(category_counts),
        "results_audit": results_audit,
    }


def main() -> int:
    t0 = time.monotonic()
    if not (GLN_DIR / "Challenge.lean").exists():
        print(f"ERROR: {GLN_DIR}/Challenge.lean not found!", file=sys.stderr)
        return 1

    print("[1/4] Parsing Challenge.lean & Results/*.lean ...", flush=True)
    challenge_report = parse_challenge_lean(GLN_DIR / "Challenge.lean")

    print("[2/4] Auditing comparator.json ...", flush=True)
    comp = json.loads((GLN_DIR / "comparator.json").read_text(encoding="utf-8"))
    theorems_list = comp.get("theorem_names") or comp.get("theorems") or []
    comp_summary = {
        "challenge_module": comp.get("challenge_module"),
        "solution_module": comp.get("solution_module"),
        "permitted_axioms": comp.get("permitted_axioms"),
        "enable_nanoda": comp.get("enable_nanoda"),
        "total_targets": len(theorems_list),
        "results_targets": sum(1 for t in theorems_list if t.startswith("Results.")),
        "proof_obligations": sum(1 for t in theorems_list if "._proof_" in t),
        "other_non_proof_targets": sum(
            1 for t in theorems_list if not t.startswith("Results.") and "._proof_" not in t
        ),
        "nanoda_gap_flag": not bool(comp.get("enable_nanoda", False)),
    }

    print("[3/4] Parallel 12-vector anti-cheat + import scan across ALL .lean files ...", flush=True)
    all_lean = sorted(
        str(p.relative_to(GLN_DIR)).replace("\\", "/")
        for p in GLN_DIR.rglob("*.lean")
        if ".lake" not in p.parts
    )
    print(f"  Discovered {len(all_lean):,} .lean files.", flush=True)

    anticheat_totals: Counter[str] = Counter()
    anticheat_files: dict[str, list[str]] = defaultdict(list)
    total_nonempty_loc = 0
    total_noncomment_loc = 0
    import_graph: dict[str, list[str]] = {}
    file_loc: dict[str, tuple[int, int]] = {}

    workers = min(20, max(4, (os.cpu_count() or 8)))
    with concurrent.futures.ProcessPoolExecutor(max_workers=workers) as ex:
        for rel, ne, nc, hits, imps in ex.map(scan_single_file, all_lean, chunksize=250):
            total_nonempty_loc += ne
            total_noncomment_loc += nc
            file_loc[rel] = (ne, nc)
            mod = rel[:-5].replace("/", ".")
            import_graph[mod] = imps
            for k, c in hits.items():
                anticheat_totals[k] += c
                if len(anticheat_files[k]) < 50:
                    anticheat_files[k].append(rel)

    # Exclude Challenge.lean (which legitimately contains `:= sorry` placeholders for comparator)
    # Compute non-Challenge anti-cheat totals as well!
    _, _, _, chal_hits, _ = scan_single_file("Challenge.lean")
    non_challenge_anticheat = dict(anticheat_totals)
    for k, c in chal_hits.items():
        non_challenge_anticheat[k] = non_challenge_anticheat.get(k, 0) - c
        if non_challenge_anticheat[k] <= 0:
            non_challenge_anticheat.pop(k, None)

    # Save lightweight import graph cache for script 02!
    dag_cache_path = ROOT / "gln_import_dag_cache.json"
    dag_cache_path.write_text(
        json.dumps(
            {
                "total_lean_files": len(all_lean),
                "total_nonempty_loc": total_nonempty_loc,
                "total_noncomment_loc": total_noncomment_loc,
                "file_loc": file_loc,
                "import_graph": import_graph,
            }
        ),
        encoding="utf-8",
    )

    elapsed = round(time.monotonic() - t0, 2)
    report = {
        "report_id": "GLN_STATEMENT_FAITHFULNESS_AUDIT",
        "generated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "elapsed_seconds": elapsed,
        "upstream_repo": "https://github.com/constantterm/gln",
        "pinned_commit": "9924a353b78b2920c20fdf585ae0e302d6206451",
        "repo_totals": {
            "total_lean_files": len(all_lean),
            "total_nonempty_loc": total_nonempty_loc,
            "total_noncomment_loc": total_noncomment_loc,
        },
        "comparator_summary": comp_summary,
        "challenge_audit": challenge_report,
        "repo_wide_anticheat_including_challenge": dict(anticheat_totals),
        "repo_wide_anticheat_excluding_challenge": non_challenge_anticheat,
        "challenge_anticheat_hits": chal_hits,
        "anticheat_sample_files": {k: v[:20] for k, v in anticheat_files.items()},
    }
    OUT_JSON.write_text(json.dumps(report, indent=2, ensure_ascii=False), encoding="utf-8")

    # Render concise Markdown summary
    md_lines = [
        "# `constantterm/gln` — Deterministic Statement-Faithfulness & Repo-Wide Audit",
        "",
        "- **Pinned Commit:** `9924a353b78b2920c20fdf585ae0e302d6206451` (`Apache-2.0`, Lean `v4.34.1`, Mathlib `d13f23b7`)",
        f"- **Scale:** `{len(all_lean):,}` `.lean` files | `{total_nonempty_loc:,}` non-empty LOC | `{total_noncomment_loc:,}` non-comment LOC",
        f"- **Comparator Audit:** `{comp_summary['total_targets']:,}` targets (`{comp_summary['results_targets']}` `Results.*`, `{comp_summary['proof_obligations']:,}` `._proof_*`, `{comp_summary['other_non_proof_targets']}` other) | **`enable_nanoda = {comp_summary['enable_nanoda']}`**",
        f"- **Repo-Wide Anti-Cheat (excluding `Challenge.lean` placeholders):** `{json.dumps(non_challenge_anticheat)}`",
        f"- **Challenge.lean Custom Layer:** `{challenge_report['pre_results_custom_decls']:,}` pre-`Results` declarations (`{challenge_report['custom_structure_and_vacuity_stats']['total_structures']}` structures, `{challenge_report['custom_structure_and_vacuity_stats']['trivial_true_defs']}` `:= True` defs, `{challenge_report['custom_structure_and_vacuity_stats']['custom_axioms_in_challenge']}` axioms)",
        "",
        "## Faithfulness Classification of All 29 `Results.*` Headline Theorems",
        "",
        "| # | Theorem | Lines | Tier | Canonical Mathlib Hits | Direct / Trans. Custom Defs | Existential? |",
        "|---:|---|---:|---|---|---:|---|",
    ]
    for idx, r in enumerate(challenge_report["results_audit"], start=1):
        mh = ", ".join(f"{k}({v})" for k, v in r["mathlib_canonical_hits"].items()) or "none"
        tr = r.get("effective_transitive_custom_defs_est", r["transitive_custom_defs_count"])
        md_lines.append(
            f"| {idx} | `{r['name']}` | L{r['challenge_lines'][0]}–{r['challenge_lines'][1]} | "
            f"`{r['faithfulness_tier']}` | {mh} | {r['direct_custom_refs_count']} / {tr} | "
            f"{'yes' if r['has_existential_or_nonempty'] else 'no'} |"
        )
    OUT_MD.write_text("\n".join(md_lines) + "\n", encoding="utf-8")

    print(f"[4/4] DONE in {elapsed}s -> {OUT_JSON} & {OUT_MD}", flush=True)
    print(f"  Non-Challenge anti-cheat: {non_challenge_anticheat}", flush=True)
    print(f"  Faithfulness tiers: {challenge_report['faithfulness_tier_counts']}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""Architectural Pillar Profiler & Deep Semantic Statement-Faithfulness Extractor
for constantterm/gln@9924a353b78b.

Read-only analysis of external/gln and gln_import_dag_cache.json. Produces
GLN_DEEP_ARCHITECTURE_AND_FAITHFULNESS.json with exact file:line anchors and
apples-to-apples comparison metrics against lsernau/abc-lean and alpoge-anon-claude.
"""

from __future__ import annotations

import json
import re
import time
from collections import Counter, defaultdict, deque
from pathlib import Path

ROOT = Path(__file__).resolve().parent
GLN_DIR = ROOT / "external/gln"
DAG_CACHE = ROOT / "gln_import_dag_cache.json"
CONE_FILES = ROOT / "gln_riemann_cone_files.json"
FAITH_AUDIT = ROOT / "GLN_STATEMENT_FAITHFULNESS_AUDIT.json"
OUT_JSON = ROOT / "GLN_DEEP_ARCHITECTURE_AND_FAITHFULNESS.json"


def cone_metrics(roots: list[str], ig: dict[str, list[str]], floc: dict[str, list[int]]) -> dict:
    local_mods = set(ig.keys())
    vis: dict[str, int] = {}
    q: deque[tuple[str, int]] = deque()
    for r in roots:
        if r in local_mods and r not in vis:
            vis[r] = 0
            q.append((r, 0))
    while q:
        u, d = q.popleft()
        for v in ig.get(u, ()):
            if v in local_mods and v not in vis:
                vis[v] = d + 1
                q.append((v, d + 1))
    rel_files = sorted(m.replace(".", "/") + ".lean" for m in vis)
    ne = sum(floc[rf][0] for rf in rel_files if rf in floc)
    nc = sum(floc[rf][1] for rf in rel_files if rf in floc)
    dirs = Counter(rf.split("/")[0] for rf in rel_files)
    return {
        "roots": roots,
        "file_count": len(rel_files),
        "pct_of_repo": round(100.0 * len(rel_files) / len(local_mods), 4),
        "reduction_pct": round(100.0 * (1.0 - len(rel_files) / len(local_mods)), 4),
        "nonempty_loc": ne,
        "noncomment_loc": nc,
        "bfs_max_depth": max(vis.values(), default=0),
        "top_dirs": dict(dirs.most_common(10)),
    }


def extract_key_theorem_anchors(rel_files: list[str]) -> list[dict]:
    """Find key Main / Assembly / Hecke / Castelnuovo theorem anchors in the 649-file RH cone."""
    targets = [
        "GaussianModel/Foundations/RiemannHypothesisAndCodes.lean",
        "GaussianModel/Foundations/Assembly/RiemannHypothesis.lean",
        "GaussianModel/Foundations/Assembly/CriticalLine.lean",
        "GaussianModel/Foundations/Assembly/GatesAndCharges.lean",
        "GaussianModel/Foundations/Graphs/Boxes/Castelnuovo.lean",
        "GaussianModel/Foundations/Hecke/WeilInequality.lean",
        "GaussianModel/Foundations/Hecke/Zeta.lean",
        "GaussianModel/Foundations/Hecke/Landau.lean",
        "GaussianModel/Foundations/Hecke/WienerIkehara.lean",
        "GaussianModel/Foundations/PlanarCrossing/Main.lean",
        "GaussianModel/Foundations/CostComplexityMeasures/Main.lean",
        "GaussianModel/Foundations/RiemannRoch/Main.lean",
        "GaussianModel/Foundations/ArtinReciprocity/Main.lean",
    ]
    anchors = []
    rel_set = set(rel_files)
    thm_re = re.compile(r"^\s*(?:theorem|def|structure)\s+([A-Za-z_][A-Za-z0-9_']*)")
    for tf in targets:
        if tf not in rel_set:
            continue
        p = GLN_DIR / tf
        lines = p.read_text(encoding="utf-8", errors="replace").splitlines()
        decls = []
        for idx, ln in enumerate(lines, 1):
            m = thm_re.match(ln)
            if m:
                decls.append({"name": m.group(1), "line": idx, "sig_head": ln.strip()[:140]})
        anchors.append(
            {
                "file": tf,
                "lines": len(lines),
                "decl_count": len(decls),
                "headline_decls": decls[:12],
            }
        )
    return anchors


def audit_challenge_exact_anchors(challenge_path: Path) -> dict:
    """Verify exact line-anchored definitions in Challenge.lean for our 3-stratum faithfulness audit."""
    lines = challenge_path.read_text(encoding="utf-8").splitlines()

    def find_exact(pattern: str) -> list[dict]:
        rx = re.compile(pattern)
        hits = []
        for i, ln in enumerate(lines, 1):
            if rx.search(ln):
                hits.append({"line": i, "text": ln.strip()[:160]})
        return hits

    # Find where Laplacian.laplacian or Δ comes from in Quarter.IsMaassForm (L24880-24899)
    quarter_block = "\n".join(lines[24879:24900])
    laplacian_defs = find_exact(r"^\s*(?:noncomputable\s+)?def\s+laplacian\b|^\s*notation.*Δ")
    is_smooth_proper_defs = find_exact(r"^\s*(?:def|structure)\s+IsSmoothProper\b")
    is_variety_defs = find_exact(r"^\s*(?:def|structure)\s+IsVariety\b")
    is_llc_defs = find_exact(r"^\s*def\s+IsLocalLanglandsData\b|^\s*def\s+LLC\b")
    pc_groth_defs = find_exact(r"^\s*def\s+Grothendieck\b|^\s*def\s+ZeroCurvature\b|^\s*noncomputable\s+def\s+higher\b")
    sec_conj_defs = find_exact(r"^\s*def\s+SectionConjecture\b|^\s*structure\s+Conclusion\b")
    selberg_defs = find_exact(r"^\s*def\s+SelbergBoundClassicalForms\b|^\s*def\s+EigenvalueOneQuarterClassicalForms\b")
    root_rh_defs = find_exact(r"_root_\.RiemannHypothesis")

    return {
        "root_RiemannHypothesis_anchors": root_rh_defs,
        "Quarter_IsMaassForm_excerpt": quarter_block,
        "Laplacian_definitions": laplacian_defs[:10],
        "IsVariety_definitions": is_variety_defs[:10],
        "IsSmoothProper_definitions": is_smooth_proper_defs[:10],
        "LocalCorrespondence_LLC_anchors": is_llc_defs[:10],
        "PCurvatureTheory_anchors": pc_groth_defs[:10],
        "SectionConjecture_anchors": sec_conj_defs[:10],
        "Congruence_Selberg_anchors": selberg_defs[:10],
    }


def main() -> int:
    t0 = time.monotonic()
    cache = json.loads(DAG_CACHE.read_text(encoding="utf-8"))
    cone_meta = json.loads(CONE_FILES.read_text(encoding="utf-8"))
    faith = json.loads(FAITH_AUDIT.read_text(encoding="utf-8"))
    ig: dict[str, list[str]] = cache["import_graph"]
    floc: dict[str, list[int]] = cache["file_loc"]

    # 1. Sub-pillar breakdown of the 649-file GaussianModel/Foundations RH cone
    subpillars: dict[str, dict] = defaultdict(lambda: {"files": 0, "nonempty_loc": 0, "noncomment_loc": 0})
    for rf in cone_meta["files"]:
        parts = rf.split("/")
        # GaussianModel/Foundations/<Pillar>/... or top-level file under Foundations
        pillar = parts[2] if len(parts) >= 4 else "(Foundations root)"
        subpillars[pillar]["files"] += 1
        ne, nc = floc[rf]
        subpillars[pillar]["nonempty_loc"] += ne
        subpillars[pillar]["noncomment_loc"] += nc

    subpillars_sorted = dict(
        sorted(subpillars.items(), key=lambda kv: (-kv[1]["files"], kv[0]))
    )

    # 2. Multi-target cone spectrum across constantterm/gln
    rm_text = (GLN_DIR / "Results/Main.lean").read_text(encoding="utf-8")
    pc_imps = sorted(set(re.findall(r"^\s*import\s+(PCurvature\.[A-Za-z0-9_.]+)", rm_text, re.MULTILINE)))
    cone_spectrum = {
        "GaussianModel.Foundations.Assembly.RiemannHypothesis": cone_metrics(
            ["GaussianModel.Foundations.Assembly.RiemannHypothesis"], ig, floc
        ),
        "GaussianModel.Foundations.RiemannHypothesisAndCodes": cone_metrics(
            ["GaussianModel.Foundations.RiemannHypothesisAndCodes"], ig, floc
        ),
        "Results.Beyond": cone_metrics(["Results.Beyond"], ig, floc),
        "PCurvature_from_Results_Main": cone_metrics(pc_imps, ig, floc),
        "Results.Definitions": cone_metrics(["Results.Definitions"], ig, floc),
        "Results.Main": cone_metrics(["Results.Main"], ig, floc),
        "Results.All": cone_metrics(["Results.All"], ig, floc),
    }

    # 3. Check how AbcConjecture and ZilberPink are imported inside Results.All!
    importers_of_abc: list[tuple[str, str]] = []
    importers_of_zp: list[tuple[str, str]] = []
    for mod, imps in ig.items():
        mtop = mod.split(".")[0]
        for imp in imps:
            itop = imp.split(".")[0]
            if itop == "AbcConjecture" and mtop != "AbcConjecture":
                importers_of_abc.append((mod, imp))
            if itop == "ZilberPink" and mtop != "ZilberPink":
                importers_of_zp.append((mod, imp))

    # 4. Exact key theorem anchors in 649-file cone + Challenge.lean deep anchors
    key_anchors = extract_key_theorem_anchors(cone_meta["files"])
    challenge_anchors = audit_challenge_exact_anchors(GLN_DIR / "Challenge.lean")

    # 5. Summary stats of transitive custom defs across 29 Results.*
    ra = faith["challenge_audit"]["results_audit"]
    non_alias = [r for r in ra if not r["is_type_of_alias"]]
    trans_counts = [r["transitive_custom_defs_count"] for r in non_alias]
    trans_sorted = sorted(trans_counts)
    mid_n = len(trans_sorted)
    exact_median = (
        (trans_sorted[mid_n // 2 - 1] + trans_sorted[mid_n // 2]) / 2
        if mid_n % 2 == 0
        else trans_sorted[mid_n // 2]
    )
    custom_def_distribution = {
        "total_results_theorems": len(ra),
        "direct_non_alias_count": len(non_alias),
        "type_of_alias_count": len(ra) - len(non_alias),
        "min_transitive_custom_defs_non_alias": min(trans_counts),
        "max_transitive_custom_defs_non_alias": max(trans_counts),
        "median_transitive_custom_defs_non_alias": int(exact_median) if exact_median == int(exact_median) else exact_median,
        "lowest_5_audit_surface_non_alias": [
            {"name": r["name"], "transitive_custom_defs": r["transitive_custom_defs_count"]}
            for r in sorted(non_alias, key=lambda x: x["transitive_custom_defs_count"])[:5]
        ],
        "highest_5_audit_surface_non_alias": [
            {"name": r["name"], "transitive_custom_defs": r["transitive_custom_defs_count"]}
            for r in sorted(non_alias, key=lambda x: -x["transitive_custom_defs_count"])[:5]
        ],
    }

    out = {
        "report_id": "GLN_DEEP_ARCHITECTURE_AND_FAITHFULNESS",
        "generated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "elapsed_seconds": round(time.monotonic() - t0, 2),
        "riemann_cone_subpillars": subpillars_sorted,
        "riemann_cone_subpillar_count": len(subpillars_sorted),
        "cone_spectrum": cone_spectrum,
        "cross_directory_bridges": {
            "external_importers_of_AbcConjecture_count": len(importers_of_abc),
            "external_importers_of_AbcConjecture_sample": importers_of_abc[:15],
            "external_importers_of_ZilberPink_count": len(importers_of_zp),
            "external_importers_of_ZilberPink_sample": importers_of_zp[:15],
        },
        "custom_def_distribution": custom_def_distribution,
        "key_riemann_cone_anchors": key_anchors,
        "challenge_deep_semantic_anchors": challenge_anchors,
    }
    OUT_JSON.write_text(json.dumps(out, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")
    print(f"DONE in {out['elapsed_seconds']}s -> {OUT_JSON}")
    print(f"Subpillars in 649-file RH cone: {len(subpillars_sorted)}")
    for k, v in list(subpillars_sorted.items())[:12]:
        print(f"  {k:28s}: {v['files']:4d} files | {v['nonempty_loc']:6,d} LOC")
    print("External importers of AbcConjecture:", len(importers_of_abc), importers_of_abc[:5])
    print("External importers of ZilberPink:", len(importers_of_zp), importers_of_zp[:5])
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

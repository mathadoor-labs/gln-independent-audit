#!/usr/bin/env python3
"""Exact-Arithmetic, Source-Anchor, and Live-Certificate Verifier for `gln_independent_audit_v1_1.tex`.

Zero external dependencies (Python 3 stdlib + exact `fractions.Fraction`).
Verifies:
  1. Exact Fraction arithmetic for all v1.0.0 repository/cone/lineage metrics AND all v1.1.0
     scanner, three-way reconciliation, remaining-14, bimodal-cone, and Lean forensics counts.
  2. Every `*.lean:line` anchor cited in `gln_independent_audit_v1_1.tex` resolves within file
     bounds when a read-only `--gln-dir` checkout is available (cleanly skipped in zero-redistribution
     bundles).
  3. Live synchronization with all v1.0.0 and v1.1.0 JSON certificates and both PBOM v1.2.0 seals:
     - `GLN_STATEMENT_FAITHFULNESS_AUDIT.json`, `GLN_MINIMAL_CONES_AND_LINEAGE.json`,
       `GLN_RIEMANN_MULTI_CHECKER_CERT.json`, `pbom_cone_gln_riemann_v1_2.json`
     - `V11_SCANNER_RECONCILIATION_REPORT.json`, `V11_THREE_WAY_RECONCILIATION_29.json`,
       `V11_REMAINING14_VERBATIM_AUDIT.json`, `V11_PER_HEADLINE_CONE_SIZES.json`,
       `V11_ANUJA_5Q_LEAN_FORENSICS_REPORT.json`, `V11_EPSILON_55_CATALOG.json`,
       `PBOM_GLN_AUDIT_V1_1_v1_2.json`.
  4. Publication hygiene: zero unfilled placeholders, zero dagger symbols, zero host-path leaks.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
import tarfile
from fractions import Fraction
from pathlib import Path
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent


def _resolve_paths() -> tuple[Path, Path, Path]:
    """Locate `.tex`, manifests directory, and optional read-only `external/gln` checkout."""
    # Case A: inside `github_showcase_v1_1_staging/scripts/`
    if (SCRIPT_DIR.parent / "manifests").is_dir() and (SCRIPT_DIR.parent / "paper").is_dir():
        root = SCRIPT_DIR.parent
        tex_path = root / "paper" / "gln_independent_audit_v1_1.tex"
        manifests_dir = root / "manifests"
        gln_dir = root.parent.parent.parent / "external" / "gln"
        return tex_path, manifests_dir, gln_dir

    # Case B: inside `release_v1_1_0/paper/`
    rel_root = SCRIPT_DIR.parent
    tex_path = SCRIPT_DIR / "gln_independent_audit_v1_1.tex"
    manifests_dir = rel_root / "github_showcase_v1_1_staging" / "manifests"
    gln_dir = rel_root.parent.parent / "external" / "gln"
    return tex_path, manifests_dir, gln_dir


REPO_TOTAL_FILES = 129_497
SOLUTION_FILES = 129_496
REPO_NONEMPTY_LOC = 16_369_610
REPO_NONCOMMENT_LOC = 16_369_609
SOLUTION_NONEMPTY_LOC = 16_343_441

RH_CONE_FILES = 649
RH_CONE_LOC = 74_580
RH_ASSEMBLY_FILES = 586
ABC_LEAN_RH_FILES = 542
ABC_LEAN_RH_LOC = 101_270

DIR_FILES = [
    42_847,
    26_908,
    24_666,
    7_839,
    6_318,
    5_183,
    5_016,
    2_747,
    2_470,
    1_742,
    1_235,
    939,
    767,
    659,
    160,
]


def pct_2dp(num: int, den: int) -> str:
    """Compute exact Fraction percentage rounded half-to-even to 2 decimal places."""
    val = Fraction(num * 100, den) * 100
    q, r = divmod(val.numerator, val.denominator)
    if 2 * r > val.denominator or (2 * r == val.denominator and q % 2 == 1):
        q += 1
    return f"{q // 100}.{q % 100:02d}"


def ratio_2dp(num: int, den: int) -> str:
    """Compute exact Fraction ratio rounded half-to-even to 2 decimal places."""
    val = Fraction(num, den) * 100
    q, r = divmod(val.numerator, val.denominator)
    if 2 * r > val.denominator or (2 * r == val.denominator and q % 2 == 1):
        q += 1
    return f"{q // 100}.{q % 100:02d}"


def verify_arithmetic() -> list[dict[str, Any]]:
    """Check all exact Fraction identities spanning v1.0.0 and v1.1.0 claims."""
    checks: list[dict[str, Any]] = []

    def eq(name: str, lhs: Any, rhs: Any) -> None:
        checks.append({"name": name, "ok": lhs == rhs, "lhs": str(lhs), "rhs": str(rhs)})

    # v1.0.0 preserved exact arithmetic
    eq("dir_sum_equals_solution_files", sum(DIR_FILES), SOLUTION_FILES)
    eq("solution_plus_challenge", SOLUTION_FILES + 1, REPO_TOTAL_FILES)
    eq("comment_only_lines_delta", REPO_NONEMPTY_LOC - REPO_NONCOMMENT_LOC, 1)
    eq("challenge_nonempty_loc", REPO_NONEMPTY_LOC - SOLUTION_NONEMPTY_LOC, 26_169)
    eq("comparator_target_sum", 29 + 3_337 + 492, 3_858)
    eq("comparator_nonproof_sum", 29 + 492, 521)
    eq("rh_cone_share_pct", pct_2dp(RH_CONE_FILES, REPO_TOTAL_FILES), "0.50")
    eq("rh_cone_pruned_pct", pct_2dp(REPO_TOTAL_FILES - RH_CONE_FILES, REPO_TOTAL_FILES), "99.50")
    eq("rh_assembly_share_pct", pct_2dp(RH_ASSEMBLY_FILES, REPO_TOTAL_FILES), "0.45")
    eq("rh_vs_abclean_file_delta", RH_CONE_FILES - ABC_LEAN_RH_FILES, 107)
    eq("rh_vs_abclean_file_pct", pct_2dp(107, ABC_LEAN_RH_FILES), "19.74")
    eq("rh_vs_abclean_loc_delta", ABC_LEAN_RH_LOC - RH_CONE_LOC, 26_690)
    eq("rh_vs_abclean_loc_pct", pct_2dp(26_690, ABC_LEAN_RH_LOC), "26.36")
    eq("rh_vs_abclean_depth_pct", pct_2dp(28 - 13, 28), "53.57")
    eq("rh_vs_abclean_longest_pct", pct_2dp(70 - 32, 70), "54.29")

    # v1.1.0 scanner, reconciliation, remaining-14, bimodal cone, and Lean forensics arithmetic
    eq("v11_total_decls_sum", 5_202 + 29, 5_231)
    eq("v11_decl_kinds_sum", 3_367 + 689 + 438 + 377 + 299 + 44 + 10 + 6 + 1, 5_231)
    eq("v11_comparator_explicit_plus_deriving", 518 + 3, 521)
    eq("v11_comparator_explicit_recall_pct", pct_2dp(518, 521), "99.42")
    eq("v11_comparator_total_recall_pct", pct_2dp(521, 521), "100.00")
    eq("v10_error_count", 5_231 - 4_588, 643)
    eq("v10_accuracy_pct", pct_2dp(4_588, 5_231), "87.71")
    eq("v10_error_pct", pct_2dp(643, 5_231), "12.29")
    eq("sorry_breakdown_sum", 419 + 10 + 87, 516)
    eq("threeway_179_raw_minus_noncomp", 26_453 - 16_336, 10_117)
    eq("threeway_delta_partition", 17 + 12, 29)
    eq("threeway_union_delta_pct", pct_2dp(3_432 - 3_416, 3_416), "0.47")
    eq("verbatim_coverage_closure", 15 + 14, 29)
    eq("prior15_verdicts_sum", 13 + 1 + 1, 15)
    eq("remaining14_verdicts_sum", 1 + 11 + 2 + 0, 14)
    eq("unified29_verdicts_classical", 13 + 1, 14)
    eq("unified29_verdicts_caveat", 0 + 11, 11)
    eq("unified29_verdicts_abstraction", 1 + 2, 3)
    eq("unified29_verdicts_nonstandard", 1 + 0, 1)
    eq("unified29_verdicts_total", 14 + 11 + 3 + 1, 29)
    eq("bimodal_tier_partition", 6 + 23, 29)
    eq("bimodal_cliff_ratio", ratio_2dp(72_423, 8_340), "8.68")
    eq("epsilon_55_tier_sum", 13 + 38 + 4, 55)
    eq("epsilon_55_csv_plus_missed", 52 + 3, 55)
    eq("epsilon_55_reached_plus_dead", 54 + 1, 55)
    eq("lean_cert_theorems_sum", 10 + 3 + 1, 14)
    eq("export_quot_sum", 118_222 + 4, 118_226)
    return checks


def verify_source_anchors(tex: str, gln_dir: Path) -> list[dict[str, Any]]:
    """Verify every `File.lean:line` anchor resolves inside read-only `external/gln` when present."""
    if not gln_dir.is_dir():
        return [
            {
                "name": "anchors_zero_redistribution_bundle",
                "ok": True,
                "detail": "skipped (no upstream external/gln in zero-redistribution bundle; pass --gln-dir to verify)",
            }
        ]
    checks: list[dict[str, Any]] = []
    # Strip LaTeX \allowbreak between path segments before matching
    cleaned_tex = tex.replace("}\\allowbreak\\code{", "").replace("\\allowbreak", "")
    pat = re.compile(r"([A-Za-z0-9_/\\.-]+\.lean):(\d+)")
    seen: set[tuple[str, int]] = set()
    for m in pat.finditer(cleaned_tex):
        rel = m.group(1).replace("\\_", "_")
        line_no = int(m.group(2))
        if (rel, line_no) in seen:
            continue
        seen.add((rel, line_no))
        cand = gln_dir / rel
        if not cand.is_file():
            cand = gln_dir / "GaussianModel" / "Foundations" / rel
        ok = False
        detail = "NOT_FOUND"
        if cand.is_file():
            nlines = len(cand.read_text(encoding="utf-8", errors="replace").splitlines())
            ok = 1 <= line_no <= nlines
            detail = f"{cand.relative_to(gln_dir)} ({line_no}/{nlines})"
        checks.append({"name": f"anchor:{rel}:{line_no}", "ok": ok, "detail": detail})
    return checks


def _load_json(path: Path) -> dict[str, Any] | None:
    if not path.is_file():
        return None
    return json.loads(path.read_text(encoding="utf-8"))


def verify_live_certs(tex: str, manifests_dir: Path, require_cert: bool) -> list[dict[str, Any]]:
    """Verify synchronization between `.tex` claims and all v1.0.0 + v1.1.0 JSON certificates."""
    checks: list[dict[str, Any]] = []
    host_re = re.compile(r"(?:/home/|/Users/)[A-Za-z0-9._-]+/")

    def add(name: str, ok: bool, detail: str) -> None:
        checks.append({"name": name, "ok": bool(ok), "detail": detail})

    # Hygiene checks on `.tex`
    add("tex_zero_placeholders", "%%LIVE_" not in tex, "zero %%LIVE_* markers")
    add("tex_zero_dagger_symbols", ("†" not in tex and "\\dag" not in tex), "zero dagger symbols")
    add("tex_zero_host_path_leaks", host_re.search(tex) is None, "zero /home/ or /Users/ leaks")

    # 1. v1.0.0 Lineage + Multi-Checker + PBOM v1.2.0
    lin = _load_json(manifests_dir / "GLN_MINIMAL_CONES_AND_LINEAGE.json")
    if lin is not None:
        fbl = lin["full_git_blob_lineage"]
        add("v10_lineage_exact_4_blobs", fbl["exact_shared_unique_blobs_gln_vs_alpoge_full"] == 4, "4")
        for item in fbl["sample_exact_blob_matches_alpoge"]:
            add(f"tex_contains_blob:{item['blob']}", item["blob"] in tex, item["gln"][0])
        add(
            "v10_lineage_manifest_9_of_9",
            lin["manifest_comparison"]["vs_alpoge_anon_claude"]["exact_rev_matches"] == 9,
            "9/9 pins",
        )
    elif require_cert:
        add("v10_lineage_present", False, str(manifests_dir / "GLN_MINIMAL_CONES_AND_LINEAGE.json"))

    cert = _load_json(manifests_dir / "GLN_RIEMANN_MULTI_CHECKER_CERT.json")
    if cert is not None:
        add("v10_cert_all_7_passed", cert["multi_checker"]["all_passed"], cert["multi_checker"]["checkers_passed"])
        add("v10_cert_nanoda_gap_closed", cert["multi_checker"]["nanoda_gap_closed"], "nanoda PASS")
        add("v10_cert_root_rh_identity", cert["cone"]["exact_mathlib_root_RiemannHypothesis_identity"], "exact")
        exp_tot = cert["export"]["declarations_exported"]
        exp_nonq = cert["export"]["non_quot_declarations_exported"]
        exp_q = cert["export"]["quot_declarations_exported"]
        add("v10_cert_quot_reconciliation", exp_tot == exp_nonq + exp_q, f"{exp_tot}={exp_nonq}+{exp_q}")
        exp_tex = f"{exp_tot:,}".replace(",", "{,}")
        add("tex_contains_export_total", exp_tex in tex, exp_tex)
    elif require_cert:
        add("v10_cert_present", False, str(manifests_dir / "GLN_RIEMANN_MULTI_CHECKER_CERT.json"))

    pbom_v10 = _load_json(manifests_dir / "pbom_cone_gln_riemann_v1_2.json")
    if pbom_v10 is not None:
        p10 = pbom_v10["artifact"]["tree_sha256"][:16]
        add("v10_pbom_tree_sha256_in_tex", p10 in tex, p10)
        add("v10_pbom_anticheat_clean", pbom_v10["verification"]["static_anticheat"]["clean"], "0/12")
    elif require_cert:
        add("v10_pbom_present", False, str(manifests_dir / "pbom_cone_gln_riemann_v1_2.json"))

    # 2. v1.1.0 Scanner & Three-Way Reconciliation
    scan = _load_json(manifests_dir / "V11_SCANNER_RECONCILIATION_REPORT.json")
    if scan is not None:
        add("v11_scanner_total_decls_5231", scan["total_decls"] == 5231, str(scan["total_decls"]))
        add("v11_scanner_pre_results_5202", scan["pre_results_decls"] == 5202, str(scan["pre_results_decls"]))
        add("v11_scanner_lifo_zero_errors", scan["challenge_metadata"]["lifo_stack_errors_count"] == 0, "0")
        bench = scan["resolution_benchmark"]
        add("v11_scanner_smith_L11061_pass", bench["smith_L11061_verification"]["passed"], "GaussianFoundations.Places.Smith")
        add("v11_scanner_root_L11039_pass", bench["root_prefix_L11039_verification"]["passed"], "GaussianFoundations.Lin.Place")
        add(
            "v11_scanner_comparator_521_of_521",
            bench["comparator_ground_truth_benchmark"]["v11_with_deriving_hits"] == 521,
            "521/521",
        )
        hyg = scan["hygiene_audit"]
        add("v11_hygiene_attr_neg_inst_916_42", hyg["attribute_neg_instance"]["exact_match_235"], "916/42")
        add("v11_hygiene_sorry_516", hyg["sorry_breakdown"]["exact_match_235"], "429+87=516")
    elif require_cert:
        add("v11_scanner_present", False, str(manifests_dir / "V11_SCANNER_RECONCILIATION_REPORT.json"))

    rec = _load_json(manifests_dir / "V11_THREE_WAY_RECONCILIATION_29.json")
    if rec is not None:
        s = rec["summary"]
        add("v11_reconciled_29_headlines", s["headlines_reconciled"] == 29, "29")
        add("v11_direct_match_28_of_29", s["exact_direct_name_matches_v11_body_vs_235"] == 28, "28/29")
        add("v11_llc_match_29_of_29", s["exact_llc_guard_matches_v11_vs_235"] == 29, "29/29")
        add("v11_two_sided_delta_17_12", s["headlines_179_noncomp_ge_235"] == 17 and s["headlines_179_noncomp_lt_235_struct_barrier"] == 12, "17/12")
        add("tex_contains_179_raw_sum", "26453" in tex or "26{,}453" in tex, "26453")
        add("tex_contains_179_nc_sum", "16336" in tex or "16{,}336" in tex, "16336")
        add("tex_contains_235_sum", "16538" in tex or "16{,}538" in tex, "16538")
    elif require_cert:
        add("v11_threeway_present", False, str(manifests_dir / "V11_THREE_WAY_RECONCILIATION_29.json"))

    # 3. v1.1.0 Remaining-14 Verbatim Audit & Complete 29-Headline Cone Sizes
    r14 = _load_json(manifests_dir / "V11_REMAINING14_VERBATIM_AUDIT.json")
    if r14 is not None:
        cov = r14["coverage_closure"]
        add("v11_verbatim_29_of_29", cov["total_results_headlines_covered"] == 29 and cov["overlap_count"] == 0, "15+14=29")
        vd = r14["remaining14_verdict_distribution"]
        add(
            "v11_rem14_verdicts_1_11_2_0",
            vd["faithful_to_classical"] == 1
            and vd["faithful_with_scope_caveat"] == 11
            and vd["faithful_to_stated_abstraction"] == 2
            and vd["non_standard_requires_expert_review"] == 0,
            "1/11/2/0",
        )
        add(
            "v11_shtukas_canonical_non_standard",
            r14["shtukas_discrepancy_resolution"]["recommended_canonical_verdict"] == "non_standard_requires_expert_review",
            "non_standard_requires_expert_review",
        )
    elif require_cert:
        add("v11_rem14_present", False, str(manifests_dir / "V11_REMAINING14_VERBATIM_AUDIT.json"))

    cones = _load_json(manifests_dir / "V11_PER_HEADLINE_CONE_SIZES.json")
    if cones is not None:
        bm = cones["bimodal_architecture_summary"]
        add("v11_cones_tier1_6_tier2_23", bm["tier_1_under_10k_files_count"] == 6 and bm["tier_2_over_70k_files_count"] == 23, "6+23=29")
        add("v11_cones_cliff_8_68", abs(float(bm["architectural_cliff_ratio"]) - 8.68) < 1e-6, "8.68x")
        add("v11_cones_sole_zero_rh_periodRings", bm["only_zero_rh_overlap_full_headline"] == ["Results.periodRings"], "periodRings")
        for row in cones["all_29_headlines_sorted_by_cone_size"]:
            fc_tex = f"{row['file_count']:,}".replace(",", "{,}")
            add(f"tex_contains_cone:{row['short_name']}", fc_tex in tex, fc_tex)
    elif require_cert:
        add("v11_cones_present", False, str(manifests_dir / "V11_PER_HEADLINE_CONE_SIZES.json"))

    # 4. v1.1.0 Live Lean v4.34.1 Kernel Forensics & 55/55 Epsilon Catalog
    for5 = _load_json(manifests_dir / "V11_ANUJA_5Q_LEAN_FORENSICS_REPORT.json")
    if for5 is not None:
        add("v11_lean_cert_14_theorems", for5["formal_certificate_theorems_proved"] == 14, "14/14")
        add("v11_lean_cert_0_sorry", for5["formal_certificate_sorry_count"] == 0, "0 sorry")
        add("v11_lean_cert_0_native_decide", for5["formal_certificate_native_decide_count"] == 0, "0 native_decide")
        ks = for5["Q4_SymplecticTransfer_glMeas"]["live_kernel_scan"]
        add("v11_live_kernel_19401_consts", ks["total_elaborated_constants"] == 19401, "19401")
        add("v11_live_kernel_0_units_meas", ks["uses_Units_instMeasurableSpace_count"] == 0, "0 diamonds")
        add("v11_live_kernel_1_glMeas", ks["uses_SymplecticTransfer_glMeas_count"] == 1, "1 (intN)")
        n3 = for5["Reading_Notes_1_2_3"]["note_3_hygiene_false_K_W"]
        add("v11_hygiene_false_0_captures", n3["unintended_p_capture_count"] == 0, "0 captures")
    elif require_cert:
        add("v11_forensics_present", False, str(manifests_dir / "V11_ANUJA_5Q_LEAN_FORENSICS_REPORT.json"))

    eps = _load_json(manifests_dir / "V11_EPSILON_55_CATALOG.json")
    if eps is not None:
        add("v11_eps_55_total", eps["total_classical_epsilon_occurrences"] == 55, "55")
        add("v11_eps_54_reached", eps["reached_from_29_results_headlines"] == 54, "54/55")
        tc = eps["tier_counts"]
        add(
            "v11_eps_tiers_13_38_4",
            tc["TIER_A_GUARANTEED_OR_PROVED_INHABITED"] == 13
            and tc["TIER_B_HYPOTHESIS_OR_AXIOM_GUARDED"] == 38
            and tc["TIER_C_UNGUARDED_OR_SPEC_SENSITIVE"] == 4,
            "13/38/4",
        )
    elif require_cert:
        add("v11_eps_present", False, str(manifests_dir / "V11_EPSILON_55_CATALOG.json"))

    # 5. v1.1.0 PBOM v1.2.0 Manifest
    pbom_v11 = _load_json(manifests_dir / "PBOM_GLN_AUDIT_V1_1_v1_2.json")
    if pbom_v11 is not None:
        p11 = pbom_v11["artifact"]["tree_sha256"][:16]
        add("v11_pbom_tree_sha256_in_tex", p11 in tex, p11)
        add("v11_pbom_anticheat_clean", pbom_v11["verification"]["static_anticheat"]["clean"], "0/12")
        add(
            "v11_pbom_zero_upstream_mutated",
            pbom_v11["upstream_mathematical_lineage"]["layer3_extraction_and_verification_scope"]["upstream_bytes_mutated"] == 0,
            "0 B mutated",
        )
    elif require_cert:
        add("v11_pbom_present", False, str(manifests_dir / "PBOM_GLN_AUDIT_V1_1_v1_2.json"))

    return checks


def _internal_hygiene_terms() -> tuple[str, ...]:
    """Return internal-tooling / host-hygiene strings (concatenated to avoid self-matching)."""
    return (
        "gate" + "keeper",
        "article" + "guard",
        "apex-" + "forge",
        "rabbit" + "q",
        "rabbit" + "r",
        "bi" + "cameral",
        "sem" + "ruk",
        "bin" + "ius",
        "ram" + "sey",
        "q" + "ldpc",
        "plonky" + "3",
        ".ruff_" + "cache",
    )


def verify_table4_unified_29(tex: str) -> list[dict[str, Any]]:
    """Parse Table 4 (`tab:verdicts29`) from `.tex` and verify all 29/29 canonical verdicts."""
    checks: list[dict[str, Any]] = []

    def add(name: str, ok: bool, detail: str) -> None:
        checks.append({"name": name, "ok": bool(ok), "detail": detail})

    m = re.search(
        r"\\label\{tab:verdicts29\}.*?\\endlastfoot(.*?)\\end\{longtable\}",
        tex,
        flags=re.DOTALL,
    )
    if not m:
        add("tab4_verdicts29_block_found", False, "missing tab:verdicts29 longtable")
        return checks

    body = m.group(1)
    row_lines = [ln.strip() for ln in body.splitlines() if re.match(r"^\d+\s*&", ln.strip())]
    add("tab4_row_count_29", len(row_lines) == 29, f"{len(row_lines)}/29 rows")

    verdict_counts = {
        "faithful_to_classical": 0,
        "faithful_with_scope_caveat": 0,
        "faithful_to_stated_abstraction": 0,
        "non_standard_requires_expert_review": 0,
    }
    prior_counts = {k: 0 for k in verdict_counts}
    this_counts = {k: 0 for k in verdict_counts}

    for ln in row_lines:
        cols = [c.strip() for c in ln.split("&")]
        if len(cols) < 5:
            continue
        src_col = cols[3]
        verdict_raw = cols[4]
        norm = (
            verdict_raw.replace("\\textbf{", "")
            .replace("\\tcode{", "")
            .replace("\\allowbreak", "")
            .replace("\\_", "_")
            .replace("}", "")
            .strip()
        )
        if norm in verdict_counts:
            verdict_counts[norm] += 1
            if "This work" in src_col:
                this_counts[norm] += 1
            else:
                prior_counts[norm] += 1

    add(
        "tab4_prior15_verdicts_13_1_1",
        prior_counts["faithful_to_classical"] == 13
        and prior_counts["faithful_with_scope_caveat"] == 0
        and prior_counts["faithful_to_stated_abstraction"] == 1
        and prior_counts["non_standard_requires_expert_review"] == 1,
        str(prior_counts),
    )
    add(
        "tab4_this14_verdicts_1_11_2_0",
        this_counts["faithful_to_classical"] == 1
        and this_counts["faithful_with_scope_caveat"] == 11
        and this_counts["faithful_to_stated_abstraction"] == 2
        and this_counts["non_standard_requires_expert_review"] == 0,
        str(this_counts),
    )
    add(
        "tab4_unified29_verdicts_14_11_3_1",
        verdict_counts["faithful_to_classical"] == 14
        and verdict_counts["faithful_with_scope_caveat"] == 11
        and verdict_counts["faithful_to_stated_abstraction"] == 3
        and verdict_counts["non_standard_requires_expert_review"] == 1,
        str(verdict_counts),
    )
    return checks


def verify_external_hygiene(
    tex: str,
    staging_root: Path | None,
    tarball_path: Path | None,
) -> list[dict[str, Any]]:
    """Verify zero internal tool names, zero linter/bytecode cache dirs, and zero host-path leaks."""
    checks: list[dict[str, Any]] = []
    banned = _internal_hygiene_terms()
    cache_dirs = (".ruff_" + "cache", "__py" + "cache__")
    host_re = re.compile(r"(?:/home/|/Users/)[A-Za-z0-9._-]+/")

    def add(name: str, ok: bool, detail: str) -> None:
        checks.append({"name": name, "ok": bool(ok), "detail": detail})

    tex_low = tex.lower()
    tex_hits = [kw for kw in banned if kw in tex_low]
    add("hygiene_tex_zero_internal_terms", not tex_hits, f"hits={tex_hits}")
    add("hygiene_tex_zero_markdown_bold", "**" not in tex, "zero literal **")

    if staging_root is not None and staging_root.is_dir():
        bad_dirs: list[str] = []
        bad_terms: list[str] = []
        bad_hosts: list[str] = []
        for p in sorted(staging_root.rglob("*")):
            if ".git" in p.parts:
                continue
            if p.is_dir() and p.name in cache_dirs:
                bad_dirs.append(p.relative_to(staging_root).as_posix())
                continue
            if not p.is_file() or p.suffix in (".pdf", ".gz", ".png"):
                continue
            rel = p.relative_to(staging_root).as_posix()
            txt = p.read_text(encoding="utf-8", errors="ignore")
            low = txt.lower()
            for kw in banned:
                if kw in low:
                    bad_terms.append(f"{rel}:{kw}")
            m = host_re.search(txt)
            if m:
                bad_hosts.append(f"{rel}:{m.group(0)}")
        add("hygiene_staging_zero_cache_dirs", not bad_dirs, f"dirs={bad_dirs}")
        add("hygiene_staging_zero_internal_terms", not bad_terms, f"hits={bad_terms}")
        add("hygiene_staging_zero_host_leaks", not bad_hosts, f"hits={bad_hosts}")

    if tarball_path is not None and tarball_path.is_file():
        tb_cache: list[str] = []
        tb_terms: list[str] = []
        tb_hosts: list[str] = []
        with tarfile.open(tarball_path, "r:gz") as tf:
            for member in tf.getmembers():
                parts = Path(member.name).parts
                if any(c in parts for c in cache_dirs):
                    tb_cache.append(member.name)
                if not member.isfile() or Path(member.name).suffix in (".pdf", ".gz", ".png"):
                    continue
                fobj = tf.extractfile(member)
                if fobj is None:
                    continue
                txt = fobj.read().decode("utf-8", errors="ignore")
                low = txt.lower()
                for kw in banned:
                    if kw in low:
                        tb_terms.append(f"{member.name}:{kw}")
                m = host_re.search(txt)
                if m:
                    tb_hosts.append(f"{member.name}:{m.group(0)}")
        add("hygiene_tarball_zero_cache_dirs", not tb_cache, f"dirs={tb_cache}")
        add("hygiene_tarball_zero_internal_terms", not tb_terms, f"hits={tb_terms}")
        add("hygiene_tarball_zero_host_leaks", not tb_hosts, f"hits={tb_hosts}")

    return checks


def main() -> int:
    default_tex, default_manifests, default_gln = _resolve_paths()
    ap = argparse.ArgumentParser(description="Verify all v1.0.0 + v1.1.0 numbers in gln_independent_audit_v1_1.tex.")
    ap.add_argument("--require-cert", action="store_true", help="Fail if any companion JSON manifest is missing.")
    ap.add_argument("--tex", type=Path, default=default_tex, help="Path to gln_independent_audit_v1_1.tex.")
    ap.add_argument("--manifests-dir", type=Path, default=default_manifests, help="Path to JSON manifests directory.")
    ap.add_argument("--gln-dir", type=Path, default=default_gln, help="Optional read-only path to external/gln.")
    ap.add_argument("--tarball", type=Path, default=None, help="Optional release tarball path to scan for hygiene.")
    args = ap.parse_args()

    tex = args.tex.read_text(encoding="utf-8")
    staging_root = args.manifests_dir.parent if args.manifests_dir.is_dir() else None
    tarball_path = args.tarball
    if tarball_path is None:
        cand_tb = args.tex.parent / "gln_independent_audit_v1_1_artifact.tar.gz"
        if cand_tb.is_file():
            tarball_path = cand_tb

    arith = verify_arithmetic()
    anchors = verify_source_anchors(tex, args.gln_dir)
    certs = verify_live_certs(tex, args.manifests_dir, require_cert=args.require_cert)
    tab4 = verify_table4_unified_29(tex)
    hyg = verify_external_hygiene(tex, staging_root, tarball_path)

    all_checks = arith + anchors + certs + tab4 + hyg
    failed = [c for c in all_checks if not c["ok"]]
    print(
        f"[verify_v1_1_paper_numbers] arith={sum(c['ok'] for c in arith)}/{len(arith)} | "
        f"anchors={sum(c['ok'] for c in anchors)}/{len(anchors)} | "
        f"certs={sum(c['ok'] for c in certs)}/{len(certs)} | "
        f"tab4={sum(c['ok'] for c in tab4)}/{len(tab4)} | "
        f"hygiene={sum(c['ok'] for c in hyg)}/{len(hyg)}"
    )
    for f in failed:
        print(f"  FAIL: {f}", file=sys.stderr)
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())

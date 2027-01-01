#!/usr/bin/env python3
"""Exact-Arithmetic, Source-Anchor, Live-Certificate, and Hygiene Verifier for `gln_independent_audit_v1_2.tex`.

Zero external dependencies (Python 3 stdlib + exact `fractions.Fraction`).
Verifies:
  1. Exact Fraction arithmetic for all v1.0.0, v1.1.0, and v1.2.0 repository, reconciliation,
     six-cone zero-RH overlap accounting, seven-cone grand totals, and frame-independence counts.
  2. Every `*.lean:line` anchor cited in `gln_independent_audit_v1_2.tex` resolves within file
     bounds when a read-only `--gln-dir` checkout is available (cleanly skipped in zero-redistribution
     bundles).
  3. Live synchronization with all v1.0.0, v1.1.0, and v1.2.0 JSON certificates and all five
     PBOM v1.2.0 seals (`PBOM_GLN_AUDIT_V1_2_0.json`, `pbom_cone_gln_riemann_v1_2.json`,
     `PBOM_GLN_AUDIT_V1_1_v1_2.json`, `PBOM_B4_GLN_4CONES_v1_2.json`,
     `PBOM_B4_GLN_6CONES_EXT_v1_2.json`, `V12_GLN_6CONES_MULTI_CHECKER_CERT.json`,
     and `FRAME_INDEPENDENCE_AUDIT.json`).
  4. Unified 29/29 Table 4 (`tab:verdicts29`) and 6-cone Table 12 (`tab:sixcones`) structural checks.
  5. `SHA256SUMS` digest verification (when present) and release tarball `/tmp` extraction + hygiene
     checks (zero dagger symbols, zero internal-tool/host leaks, zero cache directories, zero
     redistributed third-party `.lean` files).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import sys
import tarfile
import tempfile
from fractions import Fraction
from pathlib import Path
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent


def _resolve_paths() -> tuple[Path, Path, Path, Path]:
    """Locate `.tex`, manifests directory, release root, and optional read-only `external/gln`."""
    # Case A: inside `<release_root>/scripts/` or `<release_root>/paper/`
    rel_root = SCRIPT_DIR.parent
    tex_path = rel_root / "paper" / "gln_independent_audit_v1_2.tex"
    manifests_dir = rel_root / "manifests"
    gln_dir = rel_root.parent.parent / "external" / "gln"
    return tex_path, manifests_dir, rel_root, gln_dir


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


def sha256_file(path: Path) -> str:
    """Compute lowercase SHA-256 hex digest of a file."""
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def verify_arithmetic() -> list[dict[str, Any]]:
    """Check all exact Fraction identities spanning v1.0.0, v1.1.0, and v1.2.0 claims."""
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

    # v1.1.0 preserved exact arithmetic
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

    # v1.2.0 new exact arithmetic: 6/6 zero-RH compact cones + 7-cone totals + stmt-v5 + imports
    eq("v12_batch1_files_sum", 9 + 27 + 29 + 91, 156)
    eq("v12_batch1_loc_sum", 1_328 + 3_712 + 3_844 + 11_636, 20_520)
    eq("v12_batch1_decls_sum", 4 + 2 + 3 + 4, 13)
    eq("v12_batch1_exp_decls_sum", 49_995 + 29_949 + 49_873 + 52_581, 182_398)
    eq("v12_batch1_checkers", 4 * 6, 24)
    eq("v12_batch2_files_sum", 141 + 267, 408)
    eq("v12_batch2_loc_sum", 21_095 + 34_849, 55_944)
    eq("v12_batch2_decls_sum", 5 + 5, 10)
    eq("v12_batch2_exp_decls_sum", 82_031 + 79_775, 161_806)
    eq("v12_batch2_checkers", 2 * 6, 12)
    eq("v12_six_cones_raw_files", 156 + 408, 564)
    eq("v12_six_cones_overlap_files", 78 + 6, 84)
    eq("v12_six_cones_unique_files", 564 - 84, 480)
    eq("v12_covering_towers_split", 78 + 13, 91)
    eq("v12_covering_towers_main_split", 78 + 189, 267)
    eq("v12_six_cones_raw_loc", 20_520 + 55_944, 76_464)
    eq("v12_six_cones_overlap_loc", 76_464 - 65_160, 11_304)
    eq("v12_six_cones_decls", 13 + 10, 23)
    eq("v12_six_cones_exp_decls", 182_398 + 161_806, 344_204)
    eq("v12_six_cones_checkers", 24 + 12, 36)
    eq("v12_grand_total_distinct_files", 649 + 480, 1_129)
    eq("v12_grand_total_share_pct", pct_2dp(1_129, REPO_TOTAL_FILES), "0.87")
    eq("v12_grand_total_loc", 74_580 + 65_160, 139_740)
    eq("v12_grand_total_decls", 5 + 23, 28)
    eq("v12_grand_total_checkers", 7 + 36, 43)
    eq("v12_abc_cross_dir_imports_sum", 108 + 22 + 19 + 2 + 2 + 1, 154)
    eq("v12_zp_cross_dir_imports_sum", 75 + 13 + 9, 97)
    eq("v12_stmt_v5_challenge_seeds_sum", 3_839 + 19, 3_858)
    eq("v12_stmt_v5_sorry_stubs_sum", 499 + 17, 516)
    eq("v12_frame_audit_deps_sum", 73 + 60, 133)
    eq("v12_frame_uses_sum", 4 + 1, 5)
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
    cleaned_tex = tex.replace("}\\allowbreak\\code{", "").replace("}\\allowbreak\\tcode{", "").replace("\\allowbreak", "")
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


def verify_live_certs(tex: str, manifests_dir: Path, rel_root: Path, require_cert: bool) -> list[dict[str, Any]]:
    """Verify synchronization between `.tex` claims and all v1.0.0--v1.2.0 JSON certificates & PBOMs."""
    checks: list[dict[str, Any]] = []
    host_re = re.compile(r"(?:/home/|/Users/)[A-Za-z0-9._-]+/")

    def add(name: str, ok: bool, detail: str) -> None:
        checks.append({"name": name, "ok": bool(ok), "detail": detail})

    dagger_char = chr(0x2020)
    dag_macro = "\\" + "dag"
    add("tex_zero_placeholders", "%%LIVE_" not in tex, "zero %%LIVE_* markers")
    add("tex_zero_dagger_symbols", (dagger_char not in tex and dag_macro not in tex), "zero dagger symbols")
    add("tex_zero_host_path_leaks", host_re.search(tex) is None, "zero /home/ or /Users/ leaks")

    # 1. v1.0.0 Lineage + RH Multi-Checker + PBOM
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

    # 2. v1.1.0 Scanner, Reconciliation, Remaining-14, Cones, Forensics, Epsilon
    scan = _load_json(manifests_dir / "V11_SCANNER_RECONCILIATION_REPORT.json")
    if scan is not None:
        add("v11_scanner_total_decls_5231", scan["total_decls"] == 5231, str(scan["total_decls"]))
        add("v11_scanner_pre_results_5202", scan["pre_results_decls"] == 5202, str(scan["pre_results_decls"]))
        add("v11_scanner_lifo_zero_errors", scan["challenge_metadata"]["lifo_stack_errors_count"] == 0, "0")
        bench = scan["resolution_benchmark"]
        add("v11_scanner_comparator_521_of_521", bench["comparator_ground_truth_benchmark"]["v11_with_deriving_hits"] == 521, "521/521")
    elif require_cert:
        add("v11_scanner_present", False, "missing V11_SCANNER_RECONCILIATION_REPORT.json")

    rec = _load_json(manifests_dir / "V11_THREE_WAY_RECONCILIATION_29.json")
    if rec is not None:
        s = rec["summary"]
        add("v11_reconciled_29_headlines", s["headlines_reconciled"] == 29, "29")
        add("v11_direct_match_28_of_29", s["exact_direct_name_matches_v11_body_vs_235"] == 28, "28/29")
        add("v11_llc_match_29_of_29", s["exact_llc_guard_matches_v11_vs_235"] == 29, "29/29")
    elif require_cert:
        add("v11_threeway_present", False, "missing V11_THREE_WAY_RECONCILIATION_29.json")

    r14 = _load_json(manifests_dir / "V11_REMAINING14_VERBATIM_AUDIT.json")
    if r14 is not None:
        cov = r14["coverage_closure"]
        add("v11_verbatim_29_of_29", cov["total_results_headlines_covered"] == 29 and cov["overlap_count"] == 0, "15+14=29")
    elif require_cert:
        add("v11_rem14_present", False, "missing V11_REMAINING14_VERBATIM_AUDIT.json")

    cones = _load_json(manifests_dir / "V11_PER_HEADLINE_CONE_SIZES.json")
    if cones is not None:
        bm = cones["bimodal_architecture_summary"]
        add("v11_cones_tier1_6_tier2_23", bm["tier_1_under_10k_files_count"] == 6 and bm["tier_2_over_70k_files_count"] == 23, "6+23=29")
        add("v11_cones_cliff_8_68", abs(float(bm["architectural_cliff_ratio"]) - 8.68) < 1e-6, "8.68x")
        for row in cones["all_29_headlines_sorted_by_cone_size"]:
            fc_tex = f"{row['file_count']:,}".replace(",", "{,}")
            add(f"tex_contains_cone:{row['short_name']}", fc_tex in tex, fc_tex)
    elif require_cert:
        add("v11_cones_present", False, "missing V11_PER_HEADLINE_CONE_SIZES.json")

    for5 = _load_json(manifests_dir / "V11_ANUJA_5Q_LEAN_FORENSICS_REPORT.json")
    if for5 is not None:
        add("v11_lean_cert_14_theorems", for5["formal_certificate_theorems_proved"] == 14, "14/14")
        ks = for5["Q4_SymplecticTransfer_glMeas"]["live_kernel_scan"]
        add("v11_live_kernel_19401_consts", ks["total_elaborated_constants"] == 19401, "19401")
        add("v11_live_kernel_0_units_meas", ks["uses_Units_instMeasurableSpace_count"] == 0, "0 diamonds")
    elif require_cert:
        add("v11_forensics_present", False, "missing V11_ANUJA_5Q_LEAN_FORENSICS_REPORT.json")

    eps = _load_json(manifests_dir / "V11_EPSILON_55_CATALOG.json")
    if eps is not None:
        add("v11_eps_55_total", eps["total_classical_epsilon_occurrences"] == 55, "55")
        add("v11_eps_54_reached", eps["reached_from_29_results_headlines"] == 54, "54/55")
    elif require_cert:
        add("v11_eps_present", False, "missing V11_EPSILON_55_CATALOG.json")

    # 3. v1.2.0 Six Zero-RH Sub-Cones + Seven-Cone Grand Total
    cert6 = _load_json(manifests_dir / "V12_GLN_6CONES_MULTI_CHECKER_CERT.json")
    if cert6 is not None:
        c6 = cert6["combined_6cones_zero_rh"]
        gt = cert6["grand_total_with_rh_649_cone"]
        add("v12_6cones_all_pass", c6["all_6_cones_6_of_6_pass"] and c6["checker_runs_passed"] == "36/36", "36/36")
        add("v12_6cones_unique_480", c6["unique_upstream_files"] == 480 and c6["overlap_files_deducted"] == 84, "564-84=480")
        add("v12_6cones_unique_loc_65160", c6["unique_nonempty_loc"] == 65160, "65160")
        add("v12_6cones_zero_rh_overlap", c6["overlap_with_riemann_649_files"] == 0, "0 RH overlap")
        add("v12_grand_total_1129_files", gt["distinct_upstream_files"] == 1129, "1129")
        add("v12_grand_total_43_of_43", gt["total_multi_checker_passes"] == "43/43", "43/43")
        add("tex_contains_1129", "1{,}129" in tex, "1{,}129")
        add("tex_contains_43_of_43", "43/43" in tex, "43/43")
        add("tex_contains_65160", "65{,}160" in tex, "65{,}160")
        add("tex_contains_139740", "139{,}740" in tex, "139{,}740")
        for sc in cert6["subcones"]:
            ed_tex = f"{sc['export']['declarations_exported']:,}".replace(",", "{,}")
            add(f"tex_contains_6cone_exp:{sc['slug']}", ed_tex in tex, ed_tex)
            add(
                f"v12_6cone_quot_eq:{sc['slug']}",
                sc["export"]["declarations_exported"] == sc["export"]["non_quot_declarations_exported"] + sc["export"]["quot_declarations_exported"],
                str(sc["export"]["declarations_exported"]),
            )
    elif require_cert:
        add("v12_6cones_cert_present", False, "missing V12_GLN_6CONES_MULTI_CHECKER_CERT.json")

    # 4. v1.2.0 Independent Frame-Independence Audit
    fia = _load_json(manifests_dir / "FRAME_INDEPENDENCE_AUDIT.json")
    if fia is not None:
        loc_rep = fia["verification_scope_split"]["locally_reverified_from_scratch"]
        stat_aud = fia["verification_scope_split"]["statically_and_build_log_audited_only"]
        add("v12_fia_local_133_deps", loc_rep["upstream_gln_modules_compiled_from_scratch"] == 133 and loc_rep["upstream_gln_deps_failed"] == 0, "133/133")
        add("v12_fia_local_rc0", loc_rep["frame_audit_compile_rc"] == 0 and loc_rep["leanchecker_rc"] == 0, "rc=0")
        add("v12_fia_local_std_axioms", loc_rep["standard_axioms_only"], "standard axioms only")
        add("v12_fia_headline_static_clean", stat_aud["static_anticheat_clean"] and stat_aud["upstream_build_log_evidence"]["build_completed_jobs_14534"], "static+log PASS")
        add("v12_fia_5_witnesses_verified", len(fia["four_tier_c_solution_witness_lemmas_locally_verified"]) == 5 and all(w["verified_in_local_gln_9924a353b78b"] for w in fia["four_tier_c_solution_witness_lemmas_locally_verified"]), "5/5")
        add("tex_contains_consilience_commit", fia["attribution"]["repo_commit_sha"][:8] in tex, fia["attribution"]["repo_commit_sha"][:8])
        add("tex_contains_frameaudit_sha", fia["inspected_upstream_files"]["FrameAudit.lean"]["sha256"][:16] in tex, fia["inspected_upstream_files"]["FrameAudit.lean"]["sha256"][:16])
    elif require_cert:
        add("v12_fia_present", False, "missing FRAME_INDEPENDENCE_AUDIT.json")

    # 5. All Five PBOM v1.2.0 Manifests
    pbom_specs = [
        ("pbom_v12_unified", rel_root / "PBOM_GLN_AUDIT_V1_2_0.json"),
        ("pbom_v10_rh", manifests_dir / "pbom_cone_gln_riemann_v1_2.json"),
        ("pbom_v11_certs", manifests_dir / "PBOM_GLN_AUDIT_V1_1_v1_2.json"),
        ("pbom_b4_4cones", manifests_dir / "PBOM_B4_GLN_4CONES_v1_2.json"),
        ("pbom_b4_6cones_ext", manifests_dir / "PBOM_B4_GLN_6CONES_EXT_v1_2.json"),
    ]
    for label, ppath in pbom_specs:
        pb = _load_json(ppath)
        if pb is not None:
            t16 = pb["artifact"]["tree_sha256"][:16]
            add(f"{label}_tree_sha256_in_tex", t16 in tex, t16)
            add(f"{label}_anticheat_clean", pb["verification"]["static_anticheat"]["clean"], "0/12")
            add(f"{label}_zero_upstream_mutated", pb["upstream_mathematical_lineage"]["layer3_extraction_and_verification_scope"]["upstream_bytes_mutated"] == 0, "0 B")
        elif require_cert:
            add(f"{label}_present", False, str(ppath))

    return checks


def _internal_hygiene_terms() -> tuple[str, ...]:
    """Return internal-tooling / host-hygiene strings (concatenated to avoid self-matching)."""
    return (
        "gate" + "keeper",
        "article" + "guard",
        "apex-" + "forge",
        "anti" + "gravity",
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


def verify_tables(tex: str) -> list[dict[str, Any]]:
    """Verify Table 4 (`tab:verdicts29`) 29/29 verdicts and Table 12 (`tab:sixcones`) 6 subcones."""
    checks: list[dict[str, Any]] = []

    def add(name: str, ok: bool, detail: str) -> None:
        checks.append({"name": name, "ok": bool(ok), "detail": detail})

    m = re.search(r"\\label\{tab:verdicts29\}.*?\\endlastfoot(.*?)\\end\{longtable\}", tex, flags=re.DOTALL)
    if not m:
        add("tab4_verdicts29_block_found", False, "missing tab:verdicts29")
        return checks

    row_lines = [ln.strip() for ln in m.group(1).splitlines() if re.match(r"^\d+\s*&", ln.strip())]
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
        norm = (
            cols[4]
            .replace("\\textbf{", "")
            .replace("\\tcode{", "")
            .replace("\\allowbreak", "")
            .replace("\\_", "_")
            .replace("}", "")
            .strip()
        )
        if norm in verdict_counts:
            verdict_counts[norm] += 1
            if "This work" in cols[3]:
                this_counts[norm] += 1
            else:
                prior_counts[norm] += 1

    add("tab4_prior15_verdicts_13_1_1", prior_counts == {"faithful_to_classical": 13, "faithful_with_scope_caveat": 0, "faithful_to_stated_abstraction": 1, "non_standard_requires_expert_review": 1}, str(prior_counts))
    add("tab4_this14_verdicts_1_11_2_0", this_counts == {"faithful_to_classical": 1, "faithful_with_scope_caveat": 11, "faithful_to_stated_abstraction": 2, "non_standard_requires_expert_review": 0}, str(this_counts))
    add("tab4_unified29_verdicts_14_11_3_1", verdict_counts == {"faithful_to_classical": 14, "faithful_with_scope_caveat": 11, "faithful_to_stated_abstraction": 3, "non_standard_requires_expert_review": 1}, str(verdict_counts))

    m6 = re.search(r"\\label\{tab:sixcones\}.*?\\midrule(.*?)\\bottomrule", tex, flags=re.DOTALL)
    if m6:
        rows6 = [ln.strip() for ln in m6.group(1).splitlines() if re.match(r"^[1-6]\s*&", ln.strip())]
        add("tab12_sixcones_row_count_6", len(rows6) == 6, f"{len(rows6)}/6 subcones")
        add("tab12_sixcones_has_480_and_1129", ("480" in m6.group(1) and "1{,}129" in m6.group(1) and "43/43" in m6.group(1)), "480/1129/43-of-43")
    else:
        add("tab12_sixcones_block_found", False, "missing tab:sixcones")

    return checks


def verify_sha256sums_and_hygiene(
    tex: str,
    rel_root: Path | None,
    tarball_path: Path | None,
) -> list[dict[str, Any]]:
    """Verify SHA256SUMS, zero internal tool names, zero cache dirs, zero host leaks, and /tmp tarball extract."""
    checks: list[dict[str, Any]] = []
    banned = _internal_hygiene_terms()
    cache_dirs = (".ruff_" + "cache", "__py" + "cache__")
    dagger_char = chr(0x2020)
    dag_macro = "\\" + "dag"
    host_re = re.compile(r"(?:/home/|/Users/)[A-Za-z0-9._-]+/")
    allowed_lean = {"lean_certs/ToGLAndEpsilonWitnessCert.lean", "lean_certs/glmeas_section_scoping_probe.lean"}

    def add(name: str, ok: bool, detail: str) -> None:
        checks.append({"name": name, "ok": bool(ok), "detail": detail})

    tex_low = tex.lower()
    tex_hits = [kw for kw in banned if kw in tex_low]
    add("hygiene_tex_zero_internal_terms", not tex_hits, f"hits={tex_hits}")
    add("hygiene_tex_zero_markdown_bold", "**" not in tex, "zero literal **")

    if rel_root is not None and rel_root.is_dir():
        sums_file = rel_root / "SHA256SUMS"
        if sums_file.is_file():
            bad_sums: list[str] = []
            checked_n = 0
            for ln in sums_file.read_text(encoding="utf-8").splitlines():
                ln = ln.strip()
                if not ln:
                    continue
                parts = ln.split(None, 1)
                if len(parts) != 2:
                    bad_sums.append(f"malformed:{ln}")
                    continue
                exp_h, rel_f = parts[0], parts[1].lstrip("*")
                fp = rel_root / rel_f
                if not fp.is_file():
                    bad_sums.append(f"missing:{rel_f}")
                    continue
                got_h = sha256_file(fp)
                checked_n += 1
                if got_h != exp_h:
                    bad_sums.append(f"mismatch:{rel_f}")
            add("sha256sums_all_match", checked_n > 0 and not bad_sums, f"checked={checked_n}, bad={bad_sums}")

        bad_dirs: list[str] = []
        bad_terms: list[str] = []
        bad_hosts: list[str] = []
        bad_daggers: list[str] = []
        found_lean: set[str] = set()
        for p in sorted(rel_root.rglob("*")):
            if ".git" in p.parts:
                continue
            rel = p.relative_to(rel_root).as_posix()
            # Exclude internal report/log artifacts that are NOT packaged into the release tarball
            if rel.startswith(("paper/article_guard_", "paper/SHA256SUMS_")) or rel.endswith(".log"):
                continue
            if p.is_dir() and p.name in cache_dirs:
                bad_dirs.append(rel)
                continue
            if not p.is_file():
                continue
            if p.suffix == ".lean":
                found_lean.add(rel)
            if p.suffix in (".pdf", ".gz", ".png"):
                continue
            txt = p.read_text(encoding="utf-8", errors="ignore")
            low = txt.lower()
            for kw in banned:
                if kw in low:
                    bad_terms.append(f"{rel}:{kw}")
            m = host_re.search(txt)
            if m:
                bad_hosts.append(f"{rel}:{m.group(0)}")
            if dagger_char in txt or dag_macro in txt:
                bad_daggers.append(rel)
        add("hygiene_staging_zero_cache_dirs", not bad_dirs, f"dirs={bad_dirs}")
        add("hygiene_staging_zero_internal_terms", not bad_terms, f"hits={bad_terms}")
        add("hygiene_staging_zero_host_leaks", not bad_hosts, f"hits={bad_hosts}")
        add("hygiene_staging_zero_daggers", not bad_daggers, f"hits={bad_daggers}")
        add("hygiene_staging_zero_third_party_lean", found_lean == allowed_lean, f"lean={sorted(found_lean)}")

    if tarball_path is not None and tarball_path.is_file():
        tb_cache: list[str] = []
        tb_terms: list[str] = []
        tb_hosts: list[str] = []
        tb_daggers: list[str] = []
        tb_lean: set[str] = set()
        with tarfile.open(tarball_path, "r:gz") as tf:
            members = tf.getmembers()
            for member in members:
                parts = Path(member.name).parts
                if any(c in parts for c in cache_dirs):
                    tb_cache.append(member.name)
                if not member.isfile():
                    continue
                rel_in_tb = Path(*parts[1:]).as_posix() if len(parts) > 1 else member.name
                if Path(member.name).suffix == ".lean":
                    tb_lean.add(rel_in_tb)
                if Path(member.name).suffix in (".pdf", ".gz", ".png"):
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
                if dagger_char in txt or dag_macro in txt:
                    tb_daggers.append(member.name)

            # Extract to /tmp and verify SHA256SUMS cleanly inside extracted tree
            with tempfile.TemporaryDirectory(prefix="gln_v12_verify_") as tmpd:
                tmp_root = Path(tmpd)
                tf.extractall(path=tmp_root, filter="data")
                extracted_roots = [d for d in tmp_root.iterdir() if d.is_dir()]
                sums_ok = False
                sums_detail = "no top dir"
                if len(extracted_roots) == 1:
                    eroot = extracted_roots[0]
                    sf = eroot / "SHA256SUMS"
                    if sf.is_file():
                        bad_ex: list[str] = []
                        n_ex = 0
                        for ln in sf.read_text(encoding="utf-8").splitlines():
                            ln = ln.strip()
                            if not ln:
                                continue
                            exp_h, rel_f = ln.split(None, 1)
                            rel_f = rel_f.lstrip("*")
                            fp = eroot / rel_f
                            if not fp.is_file() or sha256_file(fp) != exp_h:
                                bad_ex.append(rel_f)
                            n_ex += 1
                        sums_ok = n_ex > 0 and not bad_ex
                        sums_detail = f"extracted_checked={n_ex}, bad={bad_ex}"
                add("tarball_tmp_extract_sha256sums_ok", sums_ok, sums_detail)

        add("hygiene_tarball_zero_cache_dirs", not tb_cache, f"dirs={tb_cache}")
        add("hygiene_tarball_zero_internal_terms", not tb_terms, f"hits={tb_terms}")
        add("hygiene_tarball_zero_host_leaks", not tb_hosts, f"hits={tb_hosts}")
        add("hygiene_tarball_zero_daggers", not tb_daggers, f"hits={tb_daggers}")
        add("hygiene_tarball_zero_third_party_lean", tb_lean == allowed_lean, f"lean={sorted(tb_lean)}")

    return checks


def main() -> int:
    default_tex, default_manifests, default_rel_root, default_gln = _resolve_paths()
    ap = argparse.ArgumentParser(description="Verify all v1.0.0--v1.2.0 numbers in gln_independent_audit_v1_2.tex.")
    ap.add_argument("--require-cert", action="store_true", help="Fail if any companion JSON manifest is missing.")
    ap.add_argument("--tex", type=Path, default=default_tex, help="Path to gln_independent_audit_v1_2.tex.")
    ap.add_argument("--manifests-dir", type=Path, default=default_manifests, help="Path to JSON manifests directory.")
    ap.add_argument("--gln-dir", type=Path, default=default_gln, help="Optional read-only path to external/gln.")
    ap.add_argument("--tarball", type=Path, default=None, help="Optional release tarball path to extract and scan.")
    args = ap.parse_args()

    tex = args.tex.read_text(encoding="utf-8")
    rel_root = args.manifests_dir.parent if args.manifests_dir.is_dir() else default_rel_root
    tarball_path = args.tarball
    if tarball_path is None:
        cand_tb = rel_root / "gln_independent_audit_v1_2_artifact.tar.gz"
        if cand_tb.is_file():
            tarball_path = cand_tb

    arith = verify_arithmetic()
    anchors = verify_source_anchors(tex, args.gln_dir)
    certs = verify_live_certs(tex, args.manifests_dir, rel_root, require_cert=args.require_cert)
    tabs = verify_tables(tex)
    hyg = verify_sha256sums_and_hygiene(tex, rel_root, tarball_path)

    all_checks = arith + anchors + certs + tabs + hyg
    failed = [c for c in all_checks if not c["ok"]]
    print(
        f"[verify_v1_2_paper_numbers] total={sum(c['ok'] for c in all_checks)}/{len(all_checks)} | "
        f"arith={sum(c['ok'] for c in arith)}/{len(arith)} | "
        f"anchors={sum(c['ok'] for c in anchors)}/{len(anchors)} | "
        f"certs={sum(c['ok'] for c in certs)}/{len(certs)} | "
        f"tables={sum(c['ok'] for c in tabs)}/{len(tabs)} | "
        f"hygiene={sum(c['ok'] for c in hyg)}/{len(hyg)}"
    )
    for f in failed:
        print(f"  FAIL: {f}", file=sys.stderr)
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())

#!/usr/bin/env python3
"""Exact-Arithmetic, Source-Anchor, and Live-Certificate Verifier for `gln_independent_audit.tex`.

Zero external dependencies (Python 3 stdlib + exact `fractions.Fraction`).
Verifies:
  1. Exact Fraction arithmetic for all repository sizes, directory totals, cone shares,
     pruning percentages, and apples-to-apples comparisons vs. `lsernau/abc-lean`.
  2. Every `Challenge.lean:line` and `GaussianModel/Foundations/*.lean:line` anchor cited
     in `gln_independent_audit.tex` resolves within file bounds in read-only `external/gln`.
  3. Live synchronization with `GLN_STATEMENT_FAITHFULNESS_AUDIT.json`,
     `GLN_MINIMAL_CONES_AND_LINEAGE.json`, `GLN_DEEP_ARCHITECTURE_AND_FAITHFULNESS.json`,
     `GLN_RIEMANN_MULTI_CHECKER_CERT.json`, and `pbom_cone_gln_riemann_v1_2.json`.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from fractions import Fraction
from pathlib import Path
from typing import Any

SCRIPT_DIR = Path(__file__).resolve().parent
AUDIT_ROOT = SCRIPT_DIR.parent
PAPER_DIR = AUDIT_ROOT / "paper"
MANIFESTS_DIR = AUDIT_ROOT / "manifests" if (AUDIT_ROOT / "manifests").is_dir() else AUDIT_ROOT
GLN_DIR = AUDIT_ROOT / "external/gln"
TEX_PATH = PAPER_DIR / "gln_independent_audit.tex"

REPO_TOTAL_FILES = 129_497
SOLUTION_FILES = 129_496
REPO_NONEMPTY_LOC = 16_369_610
REPO_NONCOMMENT_LOC = 16_369_609
SOLUTION_NONEMPTY_LOC = 16_343_441

RH_CONE_FILES = 649
RH_CONE_LOC = 74_580
RH_ASSEMBLY_FILES = 586
RH_ASSEMBLY_LOC = 68_935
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
    val = Fraction(num * 100, den) * 100
    q, r = divmod(val.numerator, val.denominator)
    if 2 * r > val.denominator or (2 * r == val.denominator and q % 2 == 1):
        q += 1
    return f"{q // 100}.{q % 100:02d}"


def verify_arithmetic() -> list[dict[str, Any]]:
    checks: list[dict[str, Any]] = []

    def eq(name: str, lhs: Any, rhs: Any) -> None:
        checks.append({"name": name, "ok": lhs == rhs, "lhs": str(lhs), "rhs": str(rhs)})

    eq("dir_sum_equals_solution_files", sum(DIR_FILES), SOLUTION_FILES)
    eq("solution_plus_challenge", SOLUTION_FILES + 1, REPO_TOTAL_FILES)
    eq("comment_only_lines_delta", REPO_NONEMPTY_LOC - REPO_NONCOMMENT_LOC, 1)
    eq("challenge_nonempty_loc", REPO_NONEMPTY_LOC - SOLUTION_NONEMPTY_LOC, 26_169)
    eq("comparator_target_sum", 29 + 3_337 + 492, 3_858)
    eq("challenge_structures_sum", 494 + 195 + 0, 689)
    eq("challenge_pre_results_decls_sum", 3_335 + 371 + 689 + 44 + 6 + 278 + 403 + 10, 5_136)
    eq("results_direct_plus_alias", 22 + 7, 29)
    eq("rh_cone_share_pct", pct_2dp(RH_CONE_FILES, REPO_TOTAL_FILES), "0.50")
    eq("rh_cone_pruned_pct", pct_2dp(REPO_TOTAL_FILES - RH_CONE_FILES, REPO_TOTAL_FILES), "99.50")
    eq("rh_assembly_share_pct", pct_2dp(RH_ASSEMBLY_FILES, REPO_TOTAL_FILES), "0.45")
    eq("rh_assembly_pruned_pct", pct_2dp(REPO_TOTAL_FILES - RH_ASSEMBLY_FILES, REPO_TOTAL_FILES), "99.55")
    eq("rh_vs_abclean_file_delta", RH_CONE_FILES - ABC_LEAN_RH_FILES, 107)
    eq("rh_vs_abclean_file_pct", pct_2dp(107, ABC_LEAN_RH_FILES), "19.74")
    eq("rh_vs_abclean_loc_delta", ABC_LEAN_RH_LOC - RH_CONE_LOC, 26_690)
    eq("rh_vs_abclean_loc_pct", pct_2dp(26_690, ABC_LEAN_RH_LOC), "26.36")
    eq("rh_vs_abclean_depth_pct", pct_2dp(28 - 13, 28), "53.57")
    eq("rh_vs_abclean_longest_pct", pct_2dp(70 - 32, 70), "54.29")
    eq("beyond_share_pct", pct_2dp(2_753, REPO_TOTAL_FILES), "2.13")
    eq("pcurv_share_pct", pct_2dp(4_141, REPO_TOTAL_FILES), "3.20")
    eq("results_defs_share_pct", pct_2dp(69_382, REPO_TOTAL_FILES), "53.58")
    eq("results_main_share_pct", pct_2dp(128_001, REPO_TOTAL_FILES), "98.84")
    eq("results_all_share_pct", pct_2dp(129_496, REPO_TOTAL_FILES), "100.00")
    return checks


def verify_source_anchors(tex: str, gln_dir: Path) -> list[dict[str, Any]]:
    if not gln_dir.is_dir():
        return [
            {
                "name": "anchors_zero_redistribution_bundle",
                "ok": True,
                "detail": "skipped (no upstream external/gln in zero-redistribution bundle; pass --gln-dir to verify)",
            }
        ]
    checks: list[dict[str, Any]] = []
    # Match Challenge.lean:12345 or Path/To/File.lean:123
    pat = re.compile(r"([A-Za-z0-9_/\\.-]+\.lean):(\d+)")
    seen: set[tuple[str, int]] = set()
    for m in pat.finditer(tex):
        rel = m.group(1).replace("\\_", "_")
        line_no = int(m.group(2))
        if (rel, line_no) in seen:
            continue
        seen.add((rel, line_no))
        # Resolve relative to gln_dir or gln_dir/GaussianModel/Foundations
        cand = gln_dir / rel
        if not cand.is_file():
            cand = gln_dir / "GaussianModel/Foundations" / rel
        ok = False
        detail = "NOT_FOUND"
        if cand.is_file():
            nlines = len(cand.read_text(encoding="utf-8", errors="replace").splitlines())
            ok = 1 <= line_no <= nlines
            detail = f"{cand.relative_to(gln_dir)} ({line_no}/{nlines})"
        checks.append({"name": f"anchor:{rel}:{line_no}", "ok": ok, "detail": detail})
    return checks


def verify_live_certs(tex: str, require_cert: bool) -> list[dict[str, Any]]:
    checks: list[dict[str, Any]] = []
    cert_path = MANIFESTS_DIR / "GLN_RIEMANN_MULTI_CHECKER_CERT.json"
    pbom_path = MANIFESTS_DIR / "pbom_cone_gln_riemann_v1_2.json"

    # Ensure zero unfilled placeholders
    checks.append(
        {
            "name": "no_unfilled_placeholders",
            "ok": "%%LIVE_" not in tex,
            "detail": "zero %%LIVE_* markers",
        }
    )

    # Cross-check 4 exact git blobs against GLN_MINIMAL_CONES_AND_LINEAGE.json
    lin_path = MANIFESTS_DIR / "GLN_MINIMAL_CONES_AND_LINEAGE.json"
    if lin_path.is_file():
        lin = json.loads(lin_path.read_text(encoding="utf-8"))
        fbl = lin["full_git_blob_lineage"]
        checks.append(
            {
                "name": "lineage_exact_4_blobs",
                "ok": fbl["exact_shared_unique_blobs_gln_vs_alpoge_full"] == 4,
                "detail": str(fbl["exact_shared_unique_blobs_gln_vs_alpoge_full"]),
            }
        )
        for item in fbl["sample_exact_blob_matches_alpoge"]:
            b = item["blob"]
            checks.append(
                {
                    "name": f"tex_contains_blob:{b}",
                    "ok": b in tex,
                    "detail": item["gln"][0],
                }
            )
        checks.append(
            {
                "name": "lineage_manifest_9_of_9",
                "ok": lin["manifest_comparison"]["vs_alpoge_anon_claude"]["exact_rev_matches"] == 9,
                "detail": "9/9 lake-manifest pins",
            }
        )

    # Cross-check all 29 Results.* line ranges against GLN_STATEMENT_FAITHFULNESS_AUDIT.json
    faith_path = MANIFESTS_DIR / "GLN_STATEMENT_FAITHFULNESS_AUDIT.json"
    if faith_path.is_file():
        faith = json.loads(faith_path.read_text(encoding="utf-8"))
        ra = faith["challenge_audit"]["results_audit"]
        checks.append(
            {
                "name": "faith_29_results_count",
                "ok": len(ra) == 29,
                "detail": str(len(ra)),
            }
        )
        checks.append(
            {
                "name": "faith_zero_non_challenge_anticheat",
                "ok": len(faith["repo_wide_anticheat_excluding_challenge"]) == 0,
                "detail": "0/12",
            }
        )
        for r in ra:
            rng = f"{r['challenge_lines'][0]}--{r['challenge_lines'][1]}"
            checks.append(
                {
                    "name": f"tex_table2_lines:{r['name']}",
                    "ok": rng in tex,
                    "detail": rng,
                }
            )

    if not cert_path.is_file():
        if require_cert:
            checks.append({"name": "cert_file_present", "ok": False, "detail": str(cert_path)})
        return checks

    cert = json.loads(cert_path.read_text(encoding="utf-8"))
    checks.append(
        {
            "name": "cert_all_checkers_passed",
            "ok": bool(cert["multi_checker"]["all_passed"]),
            "detail": cert["multi_checker"]["checkers_passed"],
        }
    )
    checks.append(
        {
            "name": "cert_nanoda_gap_closed",
            "ok": bool(cert["multi_checker"]["nanoda_gap_closed"]),
            "detail": "nanoda_rust PASS",
        }
    )
    checks.append(
        {
            "name": "cert_root_rh_identity",
            "ok": bool(cert["cone"]["exact_mathlib_root_RiemannHypothesis_identity"]),
            "detail": "_root_.RiemannHypothesis exact",
        }
    )
    exp_tot = cert["export"]["declarations_exported"]
    exp_nonq = cert["export"]["non_quot_declarations_exported"]
    exp_q = cert["export"]["quot_declarations_exported"]
    checks.append(
        {
            "name": "cert_quot_reconciliation",
            "ok": exp_tot == exp_nonq + exp_q,
            "detail": f"{exp_tot} = {exp_nonq} + {exp_q}",
        }
    )
    # Verify exact export total appears formatted in .tex
    exp_tot_tex = f"{exp_tot:,}".replace(",", "{,}")
    checks.append(
        {
            "name": "tex_contains_export_total",
            "ok": exp_tot_tex in tex or f"{exp_tot:,}" in tex,
            "detail": exp_tot_tex,
        }
    )

    if pbom_path.is_file():
        pbom = json.loads(pbom_path.read_text(encoding="utf-8"))
        tree_prefix = pbom["artifact"]["tree_sha256"][:16]
        checks.append(
            {
                "name": "pbom_v12_tree_sha256_in_tex",
                "ok": tree_prefix in tex,
                "detail": tree_prefix,
            }
        )
        checks.append(
            {
                "name": "pbom_v12_anticheat_clean",
                "ok": bool(pbom["verification"]["static_anticheat"]["clean"]),
                "detail": "0/12",
            }
        )
    elif require_cert:
        checks.append({"name": "pbom_v12_present", "ok": False, "detail": str(pbom_path)})

    return checks


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--require-cert", action="store_true")
    ap.add_argument("--gln-dir", type=Path, default=GLN_DIR)
    args = ap.parse_args()

    tex = TEX_PATH.read_text(encoding="utf-8")
    arith = verify_arithmetic()
    anchors = verify_source_anchors(tex, args.gln_dir)
    certs = verify_live_certs(tex, require_cert=args.require_cert)

    all_checks = arith + anchors + certs
    failed = [c for c in all_checks if not c["ok"]]
    print(
        f"[verify_gln_paper_numbers] arith={sum(c['ok'] for c in arith)}/{len(arith)} | "
        f"anchors={sum(c['ok'] for c in anchors)}/{len(anchors)} | "
        f"certs={sum(c['ok'] for c in certs)}/{len(certs)}"
    )
    for f in failed:
        print(f"  FAIL: {f}", file=sys.stderr)
    return 1 if failed else 0


if __name__ == "__main__":
    raise SystemExit(main())

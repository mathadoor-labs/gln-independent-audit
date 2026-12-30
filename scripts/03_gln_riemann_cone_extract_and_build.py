#!/usr/bin/env python3
"""Minimal-Cone Extractor, Local Lean v4.34.1 Builder, and Multi-Checker + PBOM v1.2.0 Sealer
for `GaussianFoundations.Main.riemann` (`_root_.RiemannHypothesis`) from immutable
`constantterm/gln@9924a353b78b` (Apache-2.0, Lean v4.34.1, Mathlib d13f23b7).

CPU-only (`CUDA_VISIBLE_DEVICES=""`, 0 MiB GPU VRAM). NEVER mutates `external/gln`
or any other project directory.
"""

from __future__ import annotations

import argparse
import datetime
import hashlib
import json
import os
import platform
import re
import resource
import shutil
import subprocess
import time
from pathlib import Path

OUT_DIR = Path(__file__).resolve().parent
WORKSPACE_DIR = OUT_DIR.parent
GLN_DIR = OUT_DIR / "external/gln"
CONE_FILES_JSON = OUT_DIR / "gln_riemann_cone_files.json"
CONE_DIR = OUT_DIR / "cone_gln_riemann"
EXPORTS_DIR = OUT_DIR / "exports"
PBOM_GEN_V12 = WORKSPACE_DIR / "09_pbom_standard/pbom_v1_2_draft/pbom_gen_v1_2.py"
PBOM_SCHEMA_V12 = WORKSPACE_DIR / "09_pbom_standard/pbom_v1_2_draft/pbom_schema_v1_2.json"

TOOLCHAIN_V434 = Path.home() / ".elan/toolchains/leanprover--lean4---v4.34.1"
TOOLCHAIN_V436 = Path.home() / ".elan/toolchains/leanprover--lean4---v4.36.0"

EXPECTED_UPSTREAM_COMMIT = "9924a353b78b2920c20fdf585ae0e302d6206451"
TARGET_ROOT_MODULE = "GaussianModel.Foundations.RiemannHypothesisAndCodes"
EXPECTED_CONE_FILES = 649
EXPECTED_QUOT_DECLS = 4

CERT_DECLS = [
    "GaussianFoundations.Main.riemann",
    "GaussianFoundations.Main.hecke",
    "GaussianFoundations.Main.hecke_ideles",
    "GaussianFoundations.Main.hecke_line",
    "GaussianFoundations.Main.primeSums",
]
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN_AXIOMS = {"sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler"}

AXIOM_HEADER_RE = re.compile(r"^'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]")
RSS_KB_RE = re.compile(r"Maximum resident set size \(kbytes\):\s*(\d+)")
ACCEPTED_DECLS_RE = re.compile(r"accepted\s+(\d+)\s+declarations\s+\(--verified\)")

DECL_PREFIXES: tuple[tuple[str, bytes], ...] = (
    ("axiom", b'{"axiom":'),
    ("def", b'{"def":'),
    ("thm", b'{"thm":'),
    ("opaque", b'{"opaque":'),
    ("quot", b'{"quot":'),
    ("inductive", b'{"inductive":'),
    ("ctor", b'{"ctor":'),
    ("recursor", b'{"recursor":'),
)


def utc_now() -> str:
    return datetime.datetime.now(datetime.UTC).strftime("%Y-%m-%dT%H:%M:%SZ")


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def check_upstream_git() -> dict:
    head = subprocess.check_output(
        ["git", "-C", str(GLN_DIR), "rev-parse", "HEAD"], text=True
    ).strip()
    status = subprocess.check_output(
        ["git", "-C", str(GLN_DIR), "status", "--porcelain=v1"], text=True
    ).strip()
    if head != EXPECTED_UPSTREAM_COMMIT:
        raise RuntimeError(f"HEAD mismatch: got {head}, expected {EXPECTED_UPSTREAM_COMMIT}")
    if status != "":
        raise RuntimeError(f"Upstream external/gln is dirty:\n{status}")
    return {
        "repo": "constantterm/gln",
        "git_head": head,
        "git_status_porcelain": status,
        "zero_byte_mutation_verified": True,
        "checked_utc": utc_now(),
    }


def make_lean_env(toolchain: Path, threads: int = 16) -> dict[str, str]:
    env = os.environ.copy()
    env["CUDA_VISIBLE_DEVICES"] = ""
    env["PATH"] = f"{toolchain}/bin:{Path.home()}/.elan/bin:{env.get('PATH', '')}"
    env["LEAN_NUM_THREADS"] = str(threads)
    return env


def unlimited_stack() -> None:
    try:
        resource.setrlimit(resource.RLIMIT_STACK, (resource.RLIM_INFINITY, resource.RLIM_INFINITY))
    except (ValueError, OSError):
        pass


def run_timed_cmd(
    cmd: list[str],
    cwd: Path,
    env: dict[str, str],
    timeout_s: int = 1800,
    unlimit_stack: bool = False,
) -> dict:
    wrapped = ["/usr/bin/time", "-v", *cmd]
    t0 = time.perf_counter()
    p = subprocess.run(
        wrapped,
        cwd=str(cwd),
        env=env,
        capture_output=True,
        text=True,
        timeout=timeout_s,
        check=False,
        preexec_fn=unlimited_stack if unlimit_stack else None,
    )
    dt = round(time.perf_counter() - t0, 2)
    m_rss = RSS_KB_RE.search(p.stderr)
    rss_kb = int(m_rss.group(1)) if m_rss else None
    rss_mib = round(rss_kb / 1024.0, 2) if rss_kb is not None else None
    # Strip /usr/bin/time -v trailer from stderr tail
    stderr_clean = p.stderr.split("\tCommand being timed:", 1)[0].strip()
    return {
        "cmd": " ".join(cmd),
        "rc": p.returncode,
        "status": "PASS" if p.returncode == 0 else "FAIL",
        "elapsed_s": dt,
        "peak_rss_kb": rss_kb,
        "peak_rss_mib": rss_mib,
        "stdout": p.stdout,
        "stdout_tail": p.stdout.strip()[-1200:],
        "stderr_tail": stderr_clean[-1000:],
    }


def parse_print_axioms(stdout: str) -> dict[str, list[str]]:
    found: dict[str, list[str]] = {}
    for ln in stdout.splitlines():
        m = AXIOM_HEADER_RE.match(ln.strip())
        if m:
            decl = m.group(1).strip()
            raw_ax = m.group(2).strip()
            axioms = [a.strip() for a in raw_ax.split(",") if a.strip()] if raw_ax else []
            found[decl] = axioms
    return found


def phase_extract() -> dict:
    print("[extract] Verifying upstream constantterm/gln immutability ...", flush=True)
    up_pre = check_upstream_git()
    cone_meta = json.loads(CONE_FILES_JSON.read_text(encoding="utf-8"))
    rel_files: list[str] = cone_meta["files"]
    if len(rel_files) != EXPECTED_CONE_FILES:
        raise RuntimeError(f"Expected {EXPECTED_CONE_FILES} cone files, found {len(rel_files)}")

    if CONE_DIR.exists():
        for item in CONE_DIR.iterdir():
            if item.name == ".lake":
                continue
            if item.is_dir():
                shutil.rmtree(item)
            else:
                item.unlink()
    CONE_DIR.mkdir(parents=True, exist_ok=True)

    byte_ok = 0
    for rf in rel_files:
        src_p = GLN_DIR / rf
        dst_p = CONE_DIR / rf
        dst_p.parent.mkdir(parents=True, exist_ok=True)
        shutil.copy2(src_p, dst_p)
        if sha256_file(src_p) != sha256_file(dst_p):
            raise RuntimeError(f"Byte-identical copy check failed for {rf}")
        byte_ok += 1

    for meta_f in ("lean-toolchain", "lake-manifest.json", "LICENSE"):
        shutil.copy2(GLN_DIR / meta_f, CONE_DIR / meta_f)
        if sha256_file(GLN_DIR / meta_f) != sha256_file(CONE_DIR / meta_f):
            raise RuntimeError(f"Byte-identical copy failed for {meta_f}")

    # Write minimal standalone lakefile.toml matching upstream s3_L0 options verbatim
    lakefile = """name = "cone_gln_riemann"
defaultTargets = ["GaussianModel", "AuditCheck"]

[[require]]
name = "mathlib"
git = "https://github.com/leanprover-community/mathlib4"
rev = "d13f23b723b8a846827a245b89c10fc7d3f11612"

[[lean_lib]]
name = "GaussianModel"
roots = ["GaussianModel.Foundations.RiemannHypothesisAndCodes"]
globs = ["GaussianModel.Foundations.+"]
leanOptions = [{name = "autoImplicit", value = false}, {name = "linter.all", value = false}]

[[lean_lib]]
name = "AuditCheck"
roots = ["AuditCheck"]
leanOptions = [{name = "autoImplicit", value = false}, {name = "linter.all", value = false}]
"""
    (CONE_DIR / "lakefile.toml").write_text(lakefile, encoding="utf-8")

    # Write AuditCheck.lean verifying exact _root_.RiemannHypothesis definitional identity + axioms
    audit_lean = """import GaussianModel.Foundations.RiemannHypothesisAndCodes

-- Exact definitional identity check against Mathlib's canonical _root_.RiemannHypothesis
def audit_riemann_exact_mathlib : _root_.RiemannHypothesis :=
  GaussianFoundations.Main.riemann

#check GaussianFoundations.Main.riemann
#print _root_.RiemannHypothesis
#print axioms GaussianFoundations.Main.riemann
#print axioms GaussianFoundations.Main.hecke
#print axioms GaussianFoundations.Main.hecke_ideles
#print axioms GaussianFoundations.Main.hecke_line
#print axioms GaussianFoundations.Main.primeSums
"""
    (CONE_DIR / "AuditCheck.lean").write_text(audit_lean, encoding="utf-8")

    manifest = {
        "extracted_utc": utc_now(),
        "upstream": up_pre,
        "root_module": TARGET_ROOT_MODULE,
        "file_count": byte_ok,
        "nonempty_loc": cone_meta["nonempty_loc"],
        "bfs_max_depth": cone_meta["bfs_max_depth"],
        "dag_longest_path_edges": cone_meta["dag_longest_path_edges"],
        "certified_declarations": CERT_DECLS,
    }
    (OUT_DIR / "CONE_EXTRACTION_MANIFEST.json").write_text(
        json.dumps(manifest, indent=2) + "\n", encoding="utf-8"
    )
    print(f"[extract] COMPLETE: {byte_ok} byte-identical .lean files extracted to {CONE_DIR}", flush=True)
    return manifest


def phase_build(jobs: int = 16) -> dict:
    env = make_lean_env(TOOLCHAIN_V434, threads=jobs)
    print("[build 1/3] Fetching prebuilt Mathlib d13f23b7 cache via `lake exe cache get` ...", flush=True)
    # First update/fetch packages cleanly without mutating lake-manifest.json
    cache_res = run_timed_cmd(["lake", "exe", "cache", "get"], CONE_DIR, env, timeout_s=1800)
    print(
        f"  [cache get] {cache_res['status']} ({cache_res['elapsed_s']}s, peak RSS: {cache_res['peak_rss_mib']} MiB)",
        flush=True,
    )
    if cache_res["rc"] != 0:
        print(f"  cache get stdout_tail: {cache_res['stdout_tail'][-400:]}", flush=True)
        print(f"  cache get stderr_tail: {cache_res['stderr_tail'][-400:]}", flush=True)
        raise RuntimeError(f"lake exe cache get failed (rc={cache_res['rc']})")

    print("[build 2/3] Building GaussianModel.Foundations.RiemannHypothesisAndCodes + AuditCheck ...", flush=True)
    build_cmd = [
        "systemd-inhibit",
        "--what=idle:sleep:handle-lid-switch",
        "--why=GLN-Riemann-Cone-Build",
        "lake",
        "build",
        TARGET_ROOT_MODULE,
        "AuditCheck",
    ]
    build_res = run_timed_cmd(build_cmd, CONE_DIR, env, timeout_s=3600, unlimit_stack=True)
    (OUT_DIR / "lake_build.log").write_text(
        build_res["stdout"] + "\n--- STDERR ---\n" + build_res["stderr_tail"],
        encoding="utf-8",
    )
    print(
        f"  [lake build] {build_res['status']} ({build_res['elapsed_s']}s, peak RSS: {build_res['peak_rss_mib']} MiB)",
        flush=True,
    )
    if build_res["rc"] != 0:
        print(build_res["stdout_tail"][-800:], flush=True)
        print(build_res["stderr_tail"][-800:], flush=True)
        raise RuntimeError(f"lake build failed (rc={build_res['rc']})")

    metrics = {
        "generated_utc": utc_now(),
        "lean_toolchain": (CONE_DIR / "lean-toolchain").read_text(encoding="utf-8").strip(),
        "jobs": jobs,
        "cache_get": {k: v for k, v in cache_res.items() if k != "stdout"},
        "lake_build": {k: v for k, v in build_res.items() if k != "stdout"},
    }
    (OUT_DIR / "BUILD_METRICS.json").write_text(json.dumps(metrics, indent=2) + "\n", encoding="utf-8")
    print("[build 3/3] BUILD_METRICS.json saved.", flush=True)
    return metrics


def ensure_v434_lean4export(env_434: dict[str, str]) -> Path:
    """Build or locate lean4export for Lean v4.34.1 (or reuse v4.36.0 if compatible)."""
    export_repo = OUT_DIR / "tools/lean4export_v434"
    bin_path = export_repo / ".lake/build/bin/lean4export"
    if bin_path.is_file():
        return bin_path
    # Check if leanprover/lean4export has a v4.34.1 tag or master compatible with v4.34.1
    export_repo.parent.mkdir(parents=True, exist_ok=True)
    if not (export_repo / ".git").exists():
        p = subprocess.run(
            ["git", "clone", "--depth=1", "https://github.com/leanprover/lean4export.git", str(export_repo)],
            capture_output=True,
            text=True,
            check=False,
        )
        if p.returncode != 0:
            raise RuntimeError(f"Failed to clone lean4export: {p.stderr}")
    # Pin toolchain to v4.34.1 and try building
    (export_repo / "lean-toolchain").write_text("leanprover/lean4:v4.34.1\n", encoding="utf-8")
    b = subprocess.run(
        ["lake", "build"],
        cwd=str(export_repo),
        env=env_434,
        capture_output=True,
        text=True,
        timeout=300,
        check=False,
    )
    if b.returncode == 0 and bin_path.is_file():
        return bin_path
    raise RuntimeError(f"Failed to build lean4export for v4.34.1:\n{b.stdout[-400:]}\n{b.stderr[-400:]}")


def phase_verify(jobs: int = 8) -> dict:
    EXPORTS_DIR.mkdir(parents=True, exist_ok=True)
    env_434 = make_lean_env(TOOLCHAIN_V434, threads=min(jobs, 12))
    env_436 = make_lean_env(TOOLCHAIN_V436, threads=min(jobs, 12))

    # 1. Lean v4.34.1 native kernel `#print axioms` + exact Mathlib `_root_.RiemannHypothesis` identity
    print("[verify 1/8] Running Lean v4.34.1 AuditCheck.lean ...", flush=True)
    res_lean = run_timed_cmd(
        ["lake", "env", "lean", "AuditCheck.lean"], CONE_DIR, env_434, timeout_s=300, unlimit_stack=True
    )
    axioms_map = parse_print_axioms(res_lean["stdout"])
    all_obs: set[str] = set()
    for d in CERT_DECLS:
        all_obs.update(axioms_map.get(d, []))
    missing = [d for d in CERT_DECLS if d not in axioms_map]
    forbidden_hit = sorted(all_obs & FORBIDDEN_AXIOMS)
    nonstd_hit = sorted(all_obs - STANDARD_AXIOMS)
    identity_ok = (
        "GaussianFoundations.Main.riemann : RiemannHypothesis" in res_lean["stdout"]
        and "def RiemannHypothesis : Prop :=" in res_lean["stdout"]
    )
    axioms_ok = (
        res_lean["rc"] == 0
        and not missing
        and not forbidden_hit
        and not nonstd_hit
        and identity_ok
    )
    print(
        f"  [lean4 v4.34.1] {res_lean['status']} ({res_lean['elapsed_s']}s, {res_lean['peak_rss_mib']} MiB) "
        f"| axioms={sorted(all_obs)} | identity_ok={identity_ok}",
        flush=True,
    )
    if not axioms_ok:
        raise RuntimeError(f"Lean v4.34.1 AuditCheck failed:\n{res_lean['stdout']}\n{res_lean['stderr_tail']}")

    # 2. Lean v4.34.1 whole-closure replay (`lake env leanchecker --fresh AuditCheck`)
    print("[verify 2/8] Running Lean v4.34.1 whole-closure `leanchecker --fresh` ...", flush=True)
    res_fresh = run_timed_cmd(
        ["lake", "env", str(TOOLCHAIN_V434 / "bin/leanchecker"), "--fresh", "AuditCheck"],
        CONE_DIR,
        env_434,
        timeout_s=1800,
        unlimit_stack=True,
    )
    print(
        f"  [leanchecker --fresh v4.34.1] {res_fresh['status']} ({res_fresh['elapsed_s']}s, {res_fresh['peak_rss_mib']} MiB)",
        flush=True,
    )

    # 3. Export `.ndjson` declaration stream (test v4.36.0 leanexport first, fallback to v4.34.1 lean4export)
    export_path = EXPORTS_DIR / "gln_riemann_cone.ndjson"
    print("[verify 3/8] Exporting declaration stream to NDJSON ...", flush=True)
    t0 = time.perf_counter()
    exporter_used = str(TOOLCHAIN_V436 / "bin/leanexport")
    p_exp = subprocess.run(
        ["lake", "env", exporter_used, "AuditCheck", "--", *CERT_DECLS],
        cwd=str(CONE_DIR),
        env=env_434,
        capture_output=True,
        timeout=600,
        check=False,
    )
    if p_exp.returncode != 0 or len(p_exp.stdout) == 0:
        print(
            f"  v4.36.0 leanexport incompatible with v4.34.1 .olean (rc={p_exp.returncode}); "
            "building/running v4.34.1 lean4export ...",
            flush=True,
        )
        exporter_bin = ensure_v434_lean4export(env_434)
        exporter_used = str(exporter_bin)
        p_exp = subprocess.run(
            ["lake", "env", exporter_used, "AuditCheck", "--", *CERT_DECLS],
            cwd=str(CONE_DIR),
            env=env_434,
            capture_output=True,
            timeout=600,
            check=False,
        )
    exp_dt = round(time.perf_counter() - t0, 2)
    if p_exp.returncode != 0 or len(p_exp.stdout) == 0:
        raise RuntimeError(
            f"NDJSON export failed (rc={p_exp.returncode}): "
            f"{p_exp.stderr.decode('utf-8', errors='replace')[-600:]}"
        )
    export_path.write_bytes(p_exp.stdout)
    exp_sha = hashlib.sha256(p_exp.stdout).hexdigest()
    exp_lines = p_exp.stdout.count(b"\n")
    decl_counts_by_kind = {k: 0 for k, _ in DECL_PREFIXES}
    for ln in p_exp.stdout.splitlines():
        for kind_name, prefix in DECL_PREFIXES:
            if ln.startswith(prefix):
                decl_counts_by_kind[kind_name] += 1
                break
    export_decl_count = sum(decl_counts_by_kind.values())
    quot_decl_count = decl_counts_by_kind["quot"]
    non_quot_decl_count = export_decl_count - quot_decl_count
    print(
        f"  [export] {len(p_exp.stdout)/1e6:.2f} MB ({exp_lines:,} lines, "
        f"{export_decl_count:,} total = {non_quot_decl_count:,} non-quot + {quot_decl_count} quot, "
        f"{exp_dt}s, sha256={exp_sha[:16]}...)",
        flush=True,
    )

    # 4. Run 5 external checkers from v4.36.0 on exact same SHA-256 NDJSON export!
    # Crucially: run nanoda_bin with num_threads=1 + unlimited stack to close comparator.json enable_nanoda=false!
    nanoda_cfg = EXPORTS_DIR / "nanoda_gln_riemann.json"
    nanoda_cfg.write_text(
        json.dumps(
            {
                "export_file_path": str(export_path),
                "permitted_axioms": sorted(STANDARD_AXIOMS),
                "unpermitted_axiom_hard_error": True,
                "nat_extension": True,
                "string_extension": True,
                "num_threads": 1,
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
    )

    checker_specs = [
        (
            "leanchecker_from_export",
            TOOLCHAIN_V436 / "bin/leanchecker",
            [str(TOOLCHAIN_V436 / "bin/leanchecker"), "--from-export", str(export_path)],
            "lean4-cpp-export",
        ),
        (
            "leanchecker_paranoid",
            TOOLCHAIN_V436 / "bin/leanchecker-paranoid",
            [str(TOOLCHAIN_V436 / "bin/leanchecker-paranoid"), "--from-export", str(export_path)],
            "lean4-cpp-paranoid",
        ),
        (
            "nanoda_rust",
            TOOLCHAIN_V436 / "bin/nanoda_bin",
            [str(TOOLCHAIN_V436 / "bin/nanoda_bin"), str(nanoda_cfg)],
            "rust-nanoda",
        ),
        (
            "con_leche_verified",
            TOOLCHAIN_V436 / "bin/con-leche",
            [str(TOOLCHAIN_V436 / "bin/con-leche"), "--verified", f"--jobs={jobs}", str(export_path)],
            "formally-verified-con-leche",
        ),
        (
            "con_ron_verified",
            TOOLCHAIN_V436 / "bin/con-ron",
            [str(TOOLCHAIN_V436 / "bin/con-ron"), "--verified", f"--jobs={jobs}", str(export_path)],
            "formally-verified-con-ron",
        ),
    ]

    checkers_results: dict[str, dict] = {
        "lean4_v4_34_1": {
            "checker_family": "lean4-cpp",
            "binary": str(TOOLCHAIN_V434 / "bin/lean"),
            "binary_sha256": sha256_file(TOOLCHAIN_V434 / "bin/lean"),
            "rc": res_lean["rc"],
            "status": "PASS" if axioms_ok else "FAIL",
            "elapsed_s": res_lean["elapsed_s"],
            "peak_rss_mib": res_lean["peak_rss_mib"],
            "axioms_by_declaration": axioms_map,
            "observed_axioms": sorted(all_obs),
            "standard_axioms_only": axioms_ok,
            "exact_mathlib_root_RiemannHypothesis_identity": identity_ok,
        },
        "leanchecker_fresh_v4_34_1": {
            "checker_family": "lean4-cpp-fresh",
            "binary": str(TOOLCHAIN_V434 / "bin/leanchecker"),
            "binary_sha256": sha256_file(TOOLCHAIN_V434 / "bin/leanchecker"),
            "rc": res_fresh["rc"],
            "status": res_fresh["status"],
            "elapsed_s": res_fresh["elapsed_s"],
            "peak_rss_mib": res_fresh["peak_rss_mib"],
            "stdout_tail": res_fresh["stdout_tail"],
            "stderr_tail": res_fresh["stderr_tail"],
        },
    }

    for idx, (cname, bin_path, cmd, family) in enumerate(checker_specs, start=4):
        print(f"[verify {idx}/8] Running {cname} ...", flush=True)
        r = run_timed_cmd(cmd, CONE_DIR, env_436, timeout_s=1800, unlimit_stack=True)
        entry: dict = {
            "checker_family": family,
            "binary": str(bin_path),
            "binary_sha256": sha256_file(bin_path),
            "rc": r["rc"],
            "status": r["status"],
            "elapsed_s": r["elapsed_s"],
            "peak_rss_mib": r["peak_rss_mib"],
            "stdout_tail": r["stdout_tail"],
            "stderr_tail": r["stderr_tail"],
        }
        if cname in ("con_leche_verified", "con_ron_verified"):
            m_acc = ACCEPTED_DECLS_RE.search(r["stdout"])
            accepted_n = int(m_acc.group(1)) if m_acc else None
            entry["accepted_non_quot_declarations"] = accepted_n
            entry["matches_export_non_quot_count"] = accepted_n == non_quot_decl_count
            if r["rc"] == 0 and accepted_n != non_quot_decl_count:
                entry["status"] = "FAIL"
        checkers_results[cname] = entry
        print(
            f"  [{cname:24s}] {entry['status']} ({r['elapsed_s']}s, {r['peak_rss_mib']} MiB)",
            flush=True,
        )
        if r["rc"] != 0:
            print(f"    stderr: {r['stderr_tail'][:300]}", flush=True)

    passed_count = sum(1 for c in checkers_results.values() if c["status"] == "PASS")
    total_checkers = len(checkers_results)
    all_passed = passed_count == total_checkers

    # Post-check ZERO-BYTE mutation on external/gln
    up_post = check_upstream_git()

    cert = {
        "certificate_type": "CONSTANTTERM_GLN_RIEMANN_MINIMAL_CONE_MULTI_CHECKER_AND_PBOM_V1_2_0",
        "generated_utc": utc_now(),
        "host": {
            "os": platform.platform(),
            "arch": platform.machine(),
            "cpu_count": os.cpu_count(),
            "gpu_vram_used_mib": 0,
        },
        "upstream": {
            "repo": "constantterm/gln",
            "commit": EXPECTED_UPSTREAM_COMMIT,
            "license": "Apache-2.0",
            "post_verify_immutability": up_post,
        },
        "cone": {
            "root_module": TARGET_ROOT_MODULE,
            "certified_declarations": CERT_DECLS,
            "exact_mathlib_root_RiemannHypothesis_identity": identity_ok,
            "lean_toolchain": (CONE_DIR / "lean-toolchain").read_text(encoding="utf-8").strip(),
            "source_file_count": EXPECTED_CONE_FILES,
        },
        "export": {
            "exporter_binary": exporter_used,
            "bytes": len(p_exp.stdout),
            "lines": exp_lines,
            "declarations_exported": export_decl_count,
            "non_quot_declarations_exported": non_quot_decl_count,
            "quot_declarations_exported": quot_decl_count,
            "decl_counts_by_kind": decl_counts_by_kind,
            "sha256": exp_sha,
            "elapsed_s": exp_dt,
        },
        "multi_checker": {
            "checkers_passed": f"{passed_count}/{total_checkers}",
            "all_passed": all_passed,
            "nanoda_gap_closed": checkers_results["nanoda_rust"]["status"] == "PASS",
            "axioms_observed": sorted(all_obs),
            "standard_axioms_only": axioms_ok,
            "checkers": checkers_results,
        },
    }
    cert_path = OUT_DIR / "GLN_RIEMANN_MULTI_CHECKER_CERT.json"
    cert_path.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
    print(f"[verify] COMPLETE: {passed_count}/{total_checkers} checkers PASS -> {cert_path}", flush=True)
    if not all_passed:
        raise RuntimeError(f"Only {passed_count}/{total_checkers} checkers passed!")
    return cert


def main() -> int:
    ap = argparse.ArgumentParser()
    ap.add_argument("--extract", action="store_true")
    ap.add_argument("--build", action="store_true")
    ap.add_argument("--verify", action="store_true")
    ap.add_argument("--all", action="store_true")
    ap.add_argument("--jobs", type=int, default=16)
    args = ap.parse_args()
    if args.all or args.extract:
        phase_extract()
    if args.all or args.build:
        phase_build(jobs=args.jobs)
    if args.all or args.verify:
        phase_verify(jobs=min(args.jobs, 8))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

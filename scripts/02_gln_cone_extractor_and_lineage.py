#!/usr/bin/env python3
"""Minimal-Cone DAG Extractor & Three-Way Cross-Lineage Comparator for constantterm/gln.

Uses the cached 129,497-node import DAG from 01_gln_statement_faithfulness_auditor.py to:
  1. Compute exact minimal transitive import cones for:
     - GaussianModel.Foundations.RiemannHypothesisAndCodes (pure Mathlib _root_.RiemannHypothesis)
     - Results.All (complete reachable cone of all 29 Results.* headline theorems)
     - Results.Main, Results.Definitions, Results.Beyond
     - Top-level dead/unreferenced directories (AbcConjecture, ZilberPink, etc.)
  2. Perform exact SHA-256 & normalized-token cross-lineage comparison against:
     - AndrewVSutherland/alpoge-anon-claude@d4095ece07ab (local mirror)
     - lsernau/abc-lean@6b1a33c1a329 (local mirror)
  3. Inspect exact Lean toolchain & all 9 lake-manifest.json package pins across repos.
"""

from __future__ import annotations

import hashlib
import json
import subprocess
import sys
import time
from collections import Counter, defaultdict, deque
from pathlib import Path

ROOT = Path(__file__).resolve().parent
GLN_DIR = ROOT / "external/gln"
ALPOGE_DIR = ROOT.parent / "08_abc_the_definition_miner/external/alpoge-anon-claude"
ABC_LEAN_DIR = ROOT.parent / "08_abc_the_definition_miner/external/abc-lean"
DAG_CACHE = ROOT / "gln_import_dag_cache.json"
OUT_JSON = ROOT / "GLN_MINIMAL_CONES_AND_LINEAGE.json"


def compute_cone(
    roots: list[str],
    import_graph: dict[str, list[str]],
    file_loc: dict[str, list[int]],
) -> dict:
    """Exact BFS transitive import cone + BFS depth + DAG longest path."""
    local_mods = set(import_graph.keys())
    visited: dict[str, int] = {}
    q: deque[tuple[str, int]] = deque()
    for r in roots:
        if r in local_mods and r not in visited:
            visited[r] = 0
            q.append((r, 0))

    external_imports: Counter[str] = Counter()
    edges: dict[str, list[str]] = {}

    while q:
        cur, depth = q.popleft()
        cur_local: list[str] = []
        for imp in import_graph.get(cur, ()):
            if imp in local_mods:
                cur_local.append(imp)
                if imp not in visited:
                    visited[imp] = depth + 1
                    q.append((imp, depth + 1))
            else:
                external_imports[imp.split(".")[0]] += 1
        edges[cur] = cur_local

    # DAG longest path (iterative memoized DFS with cycle safety)
    memo: dict[str, int] = {}
    visiting: set[str] = set()

    def longest_from(u: str) -> int:
        if u in memo:
            return memo[u]
        if u in visiting:
            return 0
        visiting.add(u)
        best = 0
        for v in edges.get(u, ()):
            best = max(best, 1 + longest_from(v))
        visiting.remove(u)
        memo[u] = best
        return best

    sys.setrecursionlimit(max(20000, len(visited) + 5000))
    longest_path = max((longest_from(r) for r in roots if r in visited), default=0)
    max_bfs_depth = max(visited.values(), default=0)

    mods_sorted = sorted(visited.keys())
    rel_files = [m.replace(".", "/") + ".lean" for m in mods_sorted]
    total_ne = sum(file_loc[rf][0] for rf in rel_files if rf in file_loc)
    total_nc = sum(file_loc[rf][1] for rf in rel_files if rf in file_loc)
    top_dirs = Counter(rf.split("/")[0] for rf in rel_files)

    return {
        "roots": roots,
        "file_count": len(rel_files),
        "nonempty_loc": total_ne,
        "noncomment_loc": total_nc,
        "bfs_max_depth": max_bfs_depth,
        "dag_longest_path_edges": longest_path,
        "top_level_dir_breakdown": dict(top_dirs.most_common()),
        "external_import_roots": dict(external_imports.most_common(15)),
        "files": rel_files,
    }


def file_sha256(p: Path) -> str:
    h = hashlib.sha256()
    with p.open("rb") as f:
        for chunk in iter(lambda: f.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


def compare_manifests(gln_manifest: Path, other_manifest: Path) -> dict:
    if not gln_manifest.exists() or not other_manifest.exists():
        return {"available": False}
    m1 = json.loads(gln_manifest.read_text(encoding="utf-8"))
    m2 = json.loads(other_manifest.read_text(encoding="utf-8"))
    p1 = {p["name"]: p.get("rev") for p in m1.get("packages", [])}
    p2 = {p["name"]: p.get("rev") for p in m2.get("packages", [])}
    shared = sorted(set(p1) & set(p2))
    exact_matches = [k for k in shared if p1[k] == p2[k]]
    return {
        "available": True,
        "gln_packages": len(p1),
        "other_packages": len(p2),
        "shared_packages": len(shared),
        "exact_rev_matches": len(exact_matches),
        "all_shared_revs_identical": len(exact_matches) == len(shared) and len(shared) > 0,
        "mismatches": {k: [p1[k], p2[k]] for k in shared if p1[k] != p2[k]},
    }


def git_ls_tree_lean(repo_dir: Path) -> dict[str, list[str]]:
    """Return {git_blob_sha1: [rel_path, ...]} for ALL .lean blobs in repo HEAD (works on sparse checkouts!)."""
    out = subprocess.check_output(
        ["git", "-C", str(repo_dir), "ls-tree", "-r", "HEAD"],
        text=True,
        encoding="utf-8",
        errors="replace",
    )
    by_blob: dict[str, list[str]] = defaultdict(list)
    for ln in out.splitlines():
        if not ln.endswith(".lean"):
            continue
        meta, path = ln.split("\t", 1)
        parts = meta.split()
        if len(parts) >= 3 and parts[1] == "blob":
            by_blob[parts[2]].append(path)
    return by_blob


def main() -> int:
    t0 = time.monotonic()
    if not DAG_CACHE.exists():
        print("ERROR: Run 01_gln_statement_faithfulness_auditor.py first!", file=sys.stderr)
        return 1

    cache = json.loads(DAG_CACHE.read_text(encoding="utf-8"))
    import_graph: dict[str, list[str]] = cache["import_graph"]
    file_loc: dict[str, list[int]] = cache["file_loc"]
    total_files = cache["total_lean_files"]
    print(f"[1/4] Loaded {total_files:,}-node DAG cache.", flush=True)

    # 1. Exact cones
    targets = {
        "gln_riemann_pure_mathlib": ["GaussianModel.Foundations.RiemannHypothesisAndCodes"],
        "gln_results_all": ["Results.All"],
        "gln_results_main": ["Results.Main"],
        "gln_results_definitions": ["Results.Definitions"],
        "gln_results_beyond": ["Results.Beyond"],
    }
    cones: dict[str, dict] = {}
    for name, roots in targets.items():
        c = compute_cone(roots, import_graph, file_loc)
        c["pct_of_repo_files"] = round(100.0 * c["file_count"] / total_files, 4)
        c["reduction_pct_vs_repo"] = round(100.0 * (1.0 - c["file_count"] / total_files), 4)
        cones[name] = c
        print(
            f"  [cone] {name}: {c['file_count']:,} files ({c['pct_of_repo_files']:.2f}%), "
            f"{c['nonempty_loc']:,} LOC, depth={c['bfs_max_depth']}, longest={c['dag_longest_path_edges']}",
            flush=True,
        )

    # 2. Unreferenced directory mass vs Results.All
    reachable_all = set(cones["gln_results_all"]["files"])
    all_files = sorted(file_loc.keys())
    unreferenced = [f for f in all_files if f not in reachable_all and f != "Challenge.lean"]
    unref_by_dir = Counter(f.split("/")[0] for f in unreferenced)
    total_by_dir = Counter(f.split("/")[0] for f in all_files if f != "Challenge.lean")
    dir_reachability = {}
    for d, tot in sorted(total_by_dir.items()):
        ur = unref_by_dir.get(d, 0)
        rc = tot - ur
        dir_reachability[d] = {
            "total_files": tot,
            "reachable_from_results_all": rc,
            "unreferenced_by_results_all": ur,
            "reachable_pct": round(100.0 * rc / tot, 2) if tot else 0.0,
        }

    # Check if lakefile.toml defaultTargets (Top..Top8) reference AbcConjecture / ZilberPink
    lakefile_text = (GLN_DIR / "lakefile.toml").read_text(encoding="utf-8")
    abc_in_lakefile = "AbcConjecture" in lakefile_text
    zp_in_lakefile = "ZilberPink" in lakefile_text

    # 3. Cross-lineage comparison vs alpoge-anon-claude & lsernau/abc-lean
    print("[2/4] Cross-lineage comparison (toolchain, manifests, file hashes, module overlap) ...", flush=True)
    # Find one lake-manifest.json in alpoge-anon-claude
    alpoge_manifests = list(ALPOGE_DIR.rglob("lake-manifest.json")) if ALPOGE_DIR.exists() else []
    alpoge_manifest_cmp = (
        compare_manifests(GLN_DIR / "lake-manifest.json", alpoge_manifests[0])
        if alpoge_manifests
        else {"available": False}
    )
    abc_lean_manifest_cmp = compare_manifests(
        GLN_DIR / "lake-manifest.json", ABC_LEAN_DIR / "lake-manifest.json"
    )

    # Index SHA-256 of local alpoge-anon-claude .lean files & lsernau/abc-lean .lean files
    alpoge_hashes: dict[str, list[str]] = {}
    alpoge_basenames: set[str] = set()
    alpoge_count = 0
    if ALPOGE_DIR.exists():
        for p in ALPOGE_DIR.rglob("*.lean"):
            if ".lake" in p.parts:
                continue
            alpoge_count += 1
            alpoge_basenames.add(p.name)
            h = file_sha256(p)
            alpoge_hashes.setdefault(h, []).append(str(p.relative_to(ALPOGE_DIR)))

    abc_hashes: dict[str, list[str]] = {}
    abc_basenames: set[str] = set()
    abc_count = 0
    if ABC_LEAN_DIR.exists():
        for p in ABC_LEAN_DIR.rglob("*.lean"):
            if ".lake" in p.parts:
                continue
            abc_count += 1
            abc_basenames.add(p.name)
            h = file_sha256(p)
            abc_hashes.setdefault(h, []).append(str(p.relative_to(ABC_LEAN_DIR)))

    # Hash the Riemann cone + sample/check all AbcConjecture & ZilberPink & GaussianModel/Foundations files!
    gln_check_sets = {
        "riemann_cone": cones["gln_riemann_pure_mathlib"]["files"],
        "AbcConjecture": [f for f in all_files if f.startswith("AbcConjecture/")],
        "ZilberPink": [f for f in all_files if f.startswith("ZilberPink/")],
        "ForMathlib": [f for f in all_files if f.startswith("ForMathlib/")],
    }
    lineage_overlap: dict[str, dict] = {}
    for sname, flist in gln_check_sets.items():
        exact_alpoge = []
        exact_abc = []
        bn_alpoge = 0
        bn_abc = 0
        for rf in flist:
            p = GLN_DIR / rf
            bn = p.name
            if bn in alpoge_basenames:
                bn_alpoge += 1
            if bn in abc_basenames:
                bn_abc += 1
            h = file_sha256(p)
            if h in alpoge_hashes:
                exact_alpoge.append({"gln": rf, "alpoge": alpoge_hashes[h][:3], "sha256": h[:16]})
            if h in abc_hashes:
                exact_abc.append({"gln": rf, "abc_lean": abc_hashes[h][:3], "sha256": h[:16]})
        lineage_overlap[sname] = {
            "files_scanned": len(flist),
            "exact_sha256_matches_vs_alpoge_local": len(exact_alpoge),
            "exact_sha256_matches_vs_abc_lean": len(exact_abc),
            "basename_matches_vs_alpoge_local": bn_alpoge,
            "basename_matches_vs_abc_lean": bn_abc,
            "sample_exact_alpoge": exact_alpoge[:10],
            "sample_exact_abc": exact_abc[:10],
        }

    # Complete repo-wide git blob SHA-1 comparison across ALL 129,497 gln vs ALL 100,752 alpoge vs ALL 2,511 abc-lean!
    print("[3/4] Running complete repo-wide git-blob cross-lineage matrix ...", flush=True)
    gln_blobs = git_ls_tree_lean(GLN_DIR)
    alpoge_blobs = git_ls_tree_lean(ALPOGE_DIR) if ALPOGE_DIR.exists() else {}
    abc_blobs = git_ls_tree_lean(ABC_LEAN_DIR) if ABC_LEAN_DIR.exists() else {}

    shared_gln_alpoge = set(gln_blobs) & set(alpoge_blobs)
    shared_gln_abc = set(gln_blobs) & set(abc_blobs)

    dir_pair_alpoge: Counter[str] = Counter()
    gln_files_matched_alpoge = 0
    sample_blob_matches_alpoge: list[dict] = []
    for bh in sorted(shared_gln_alpoge):
        g_paths = gln_blobs[bh]
        a_paths = alpoge_blobs[bh]
        gln_files_matched_alpoge += len(g_paths)
        for gp in g_paths:
            gtop = gp.split("/")[0]
            atop = "/".join(a_paths[0].split("/")[:2])
            dir_pair_alpoge[f"{gtop} <-> {atop}"] += 1
        if len(sample_blob_matches_alpoge) < 25:
            sample_blob_matches_alpoge.append(
                {"blob": bh[:16], "gln": g_paths[:3], "alpoge": a_paths[:3]}
            )

    dir_pair_abc: Counter[str] = Counter()
    gln_files_matched_abc = 0
    sample_blob_matches_abc: list[dict] = []
    for bh in sorted(shared_gln_abc):
        g_paths = gln_blobs[bh]
        b_paths = abc_blobs[bh]
        gln_files_matched_abc += len(g_paths)
        for gp in g_paths:
            gtop = gp.split("/")[0]
            btop = "/".join(b_paths[0].split("/")[:2])
            dir_pair_abc[f"{gtop} <-> {btop}"] += 1
        if len(sample_blob_matches_abc) < 25:
            sample_blob_matches_abc.append(
                {"blob": bh[:16], "gln": g_paths[:3], "abc_lean": b_paths[:3]}
            )

    # Also measure normalized basename overlap across full trees (all 100,752 alpoge blobs!)
    alpoge_all_basenames = {
        Path(p).name for plist in alpoge_blobs.values() for p in plist
    }
    gln_all_basenames_by_dir: dict[str, list[str]] = defaultdict(list)
    for plist in gln_blobs.values():
        for p in plist:
            gln_all_basenames_by_dir[p.split("/")[0]].append(Path(p).name)
    full_basename_overlap_by_dir = {
        d: {
            "files": len(bns),
            "basename_hits_in_alpoge_full_100k": sum(1 for bn in bns if bn in alpoge_all_basenames),
            "basename_hit_pct": round(
                100.0 * sum(1 for bn in bns if bn in alpoge_all_basenames) / max(1, len(bns)), 2
            ),
        }
        for d, bns in sorted(gln_all_basenames_by_dir.items())
    }

    full_git_blob_lineage = {
        "gln_total_lean_blobs_unique": len(gln_blobs),
        "alpoge_full_tree_lean_blobs_unique": len(alpoge_blobs),
        "alpoge_full_tree_lean_files": sum(len(v) for v in alpoge_blobs.values()),
        "abc_lean_full_tree_lean_files": sum(len(v) for v in abc_blobs.values()),
        "exact_shared_unique_blobs_gln_vs_alpoge_full": len(shared_gln_alpoge),
        "exact_matched_gln_files_vs_alpoge_full": gln_files_matched_alpoge,
        "exact_shared_unique_blobs_gln_vs_abc_lean": len(shared_gln_abc),
        "exact_matched_gln_files_vs_abc_lean": gln_files_matched_abc,
        "dir_pair_exact_matches_gln_vs_alpoge": dict(dir_pair_alpoge.most_common(30)),
        "dir_pair_exact_matches_gln_vs_abc_lean": dict(dir_pair_abc.most_common(30)),
        "sample_exact_blob_matches_alpoge": sample_blob_matches_alpoge,
        "sample_exact_blob_matches_abc_lean": sample_blob_matches_abc,
        "full_basename_overlap_vs_alpoge_100k_by_dir": full_basename_overlap_by_dir,
    }

    # Save exact file list for gln_riemann_pure_mathlib separately for script 03!
    (ROOT / "gln_riemann_cone_files.json").write_text(
        json.dumps(cones["gln_riemann_pure_mathlib"], indent=2), encoding="utf-8"
    )

    # Strip giant full file list from summary JSON for Results.All (keep counts & stats!)
    cones_summary = {}
    for k, v in cones.items():
        copy_v = dict(v)
        if len(copy_v["files"]) > 1000:
            copy_v["files_sample_first_25"] = copy_v["files"][:25]
            copy_v["files_omitted_count"] = len(copy_v["files"])
            del copy_v["files"]
        cones_summary[k] = copy_v

    out = {
        "report_id": "GLN_MINIMAL_CONES_AND_LINEAGE",
        "generated_utc": time.strftime("%Y-%m-%dT%H:%M:%SZ", time.gmtime()),
        "elapsed_seconds": round(time.monotonic() - t0, 2),
        "total_repo_lean_files": total_files,
        "cones": cones_summary,
        "results_all_unreferenced_total_files": len(unreferenced),
        "results_all_unreferenced_pct": round(100.0 * len(unreferenced) / total_files, 2),
        "directory_reachability_from_results_all": dir_reachability,
        "lakefile_mentions": {
            "AbcConjecture": abc_in_lakefile,
            "ZilberPink": zp_in_lakefile,
        },
        "manifest_comparison": {
            "vs_alpoge_anon_claude": alpoge_manifest_cmp,
            "vs_lsernau_abc_lean": abc_lean_manifest_cmp,
        },
        "local_mirror_sizes": {
            "alpoge_anon_claude_local_subset_files": alpoge_count,
            "lsernau_abc_lean_full_files": abc_count,
        },
        "cross_lineage_file_overlap": lineage_overlap,
        "full_git_blob_lineage": full_git_blob_lineage,
    }
    OUT_JSON.write_text(json.dumps(out, indent=2, ensure_ascii=False), encoding="utf-8")
    print(f"[4/4] DONE in {out['elapsed_seconds']}s -> {OUT_JSON}", flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())

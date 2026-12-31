# Attribution and Three-Layer Credit Notice (`v1.1.0`)

This repository distributes **zero third-party `.lean` source files** from any upstream formalization (`0 B` mutated upstream). All original extraction/reconciliation scripts, statement-faithfulness maps, PBOM v1.2.0 manifests, verification certificates, our two standalone original Lean `v4.34.1` witness/probe files (`lean_certs/ToGLAndEpsilonWitnessCert.lean` and `lean_certs/glmeas_section_scoping_probe.lean`), and expository text belong strictly to **Layer 3 (independent auditing, formal witness certification, and exposition)** and claim **zero mathematical priority or formalization authorship** over Layers 1 and 2.

## Layer 1 — Original Classical Mathematics
All underlying mathematical conjectures and foundational theorems belong strictly to their historical authors:
- B. Riemann (1859), E. Hecke (1917), E. Landau (1905) — Riemann hypothesis and Hecke $L$-functions.
- R. P. Langlands (1970), G. Henniart (2000), L. Lafforgue (2002) — Langlands reciprocity and functoriality for $\mathrm{GL}_n$.
- A. Selberg (1965) — Selberg eigenvalue $1/4$ conjecture for congruence subgroups.
- P. Deligne (1974, 1980), J.-M. Fontaine & B. Mazur (1995) — Weil conjectures, purity, weight–monodromy, and geometric Galois representations.
- A. Grothendieck & N. M. Katz (1970, 1972) — Grothendieck section conjecture and Grothendieck–Katz $p$-curvature conjecture.

## Layer 2 — Upstream Formalizations & Concurrent Independent Community Audits
- **`constantterm/gln`** (commit `9924a353b78b2920c20fdf585ae0e302d6206451`, December 29, 2026, `Apache-2.0`, Lean `v4.34.1`, Mathlib `d13f23b7`): Primary audited repository (`129,497` `.lean` files, `29` `Results.*` headline declarations).
- **`AndrewVSutherland/alpoge-anon-claude`** (commit `d4095ece07abc1a29b3b774a14932f72dc158b13`, `Apache-2.0`, Lean `v4.34.1`, Mathlib `d13f23b7`) and MIT verification record (`https://math.mit.edu/~drew/gln/`): Cross-lineage baseline (`9/9` Lake pins, `4` exact git blobs) and concurrent cluster-scale verification.
- **`lsernau/abc-lean`** (commit `6b1a33c1a32933e35fb9584b09ac00f74f4eea16`, `Apache-2.0`, Lean `v4.36.0`): Apples-to-apples baseline for `Theorems.Riemann` (`542` files, `101,270` LOC).
- **`@LostInIntrospection` (`LostInIntrospection/lean4export-dag`, commit `cc2c3bae`, GitHub Issue `#179`, `NOASSERTION`):** Concurrent Stage 2 DuckDB kernel-export analysis (`246,216,165` edges), initial `15/29` verbatim headline audits, and `6` deep-leaf audits cross-reconciled in `v1.1.0`.
- **`@Anuja-Khatri` (`Anuja-Khatri/consilience-gln-statement-map`, commit `28afe07a`, GitHub Issue `#235`, `NOASSERTION`):** Concurrent statement map, `52`-row `epsilon_values.csv`, five technical audit questions, and three reading notes cross-reconciled and resolved in `v1.1.0`.
- **`@itzikgolo` (GitHub Issue `#235` comments, December 31, 2026):** Independent trace of `Complete.GoodReduction` / `Proper.GoodReduction` (Q1) and formal Lean `v4.34.1` proof of `Cover.completion_unique` (Q5), complemented by our downstream transport proof `cover_compl_red_eq_transport`.
- **The Mathlib Community (`leanprover-community/mathlib4`, `Apache-2.0`):** Canonical Lean 4 formalizations of `_root_.RiemannHypothesis`, `DirichletCharacter`, `UpperHalfPlane`, `Laplacian`, `NumberField`, `Scheme`, `PowerSeries`, and `BorelSpace`.

## Layer 3 — Independent Audit & Formal Witness Tooling (This Package, `v1.1.0`)
- **Author:** Kasım Emre Aksoy (Independent Researcher, Istanbul, Türkiye; ORCID `0009-0009-9200-5274`).
- **Licensing:** Exposition (`paper/`): `CC-BY-4.0`; original Python scripts, standalone original Lean certificates (`lean_certs/`), PBOM v1.2.0 manifests, and CI workflows: `Apache-2.0`.

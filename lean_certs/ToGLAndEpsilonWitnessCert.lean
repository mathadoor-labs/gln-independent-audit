import Mathlib

/-!
# Formal Lean v4.34.1 Witness & Transport Certificates for `constantterm/gln` Audit (v1.1)

Zero-`sorry`, zero-`native_decide`, standard-axioms-only (`propext`, `Classical.choice`, `Quot.sound`)
formal proofs resolving key questions from Issue #235 on `Challenge.lean`
(SHA-256 `7192667d9446d5714487fb3907e57df3184e74b949f0810ab0477fc7f0b54e1d`):

1. **Q3 (`AutomorphicRepresentationsGL.toGL`, L924):** Formal invertibility witnesses for ALL THREE
   call sites in `Challenge.lean`:
   - `tilde` (L927): `(g⁻¹).valᵀ` (unconditional for all `g : GL (Fin n) A`),
   - `blk` (L938): block lower-triangular matrix (under `m ≤ n`, guarded by `m < n` at L981),
   - `partialLongWeylElement₂` (L943): self-inverse permutation matrix (unconditional for all `n m : ℕ`).
2. **Q3 (Additional Algebraic `Classical.epsilon` Witnesses):**
   - `SymplecticTransfer.Jn` (L294): anti-diagonal involution `J_n^2 = I_n`,
   - `AutomorphicRepresentationsGL.centralCharacterNegOne` (L907): `c = 1 ∨ c = -1` for EVERY
     irreducible `ℂ`-representation (pure linear algebra via `±1`-eigenspaces, no Schur/admissibility needed),
   - `AutomorphicRepresentationsGL.Hecke.loc` (L1641): unique `MonoidHom` composition,
   - `ShtukaTheory.complete` (L27841): every equipartition on a finite nonempty type `Ω` admits a
     complementary `r : Setoid Ω` forming a bijective chart `![q, r]`.
3. **Q4 (`SymplecticTransfer.glMeas`, L78 vs Mathlib `Units.instMeasurableSpace`):**
   - `isInducing_units_val_GL`: `Units.val : GL (Fin n) K → Matrix (Fin n) (Fin n) K` is a
     topological embedding (`Topology.IsInducing`) for any topological field `K`,
   - `borel_GL_eq_units_instMeasurableSpace`: for any second-countable topological field `K` with
     `BorelSpace K` (e.g. `ℝ`, `ℂ`, `v.adicCompletion F` under `borel _`),
     `borel (GL (Fin n) K) = Units.instMeasurableSpace` propositionally as σ-algebras!
4. **Q5 (`Cover.Compl`, L29052 — Closing `@itzikgolo`'s open downstream transport question):**
   - `cover_compl_red_eq_transport`: the sole terminal downstream proposition `HeightedPlaceSystem.In.red_eq`
     (L29260) is logically invariant (`↔`) under any rank-preserving order-isomorphism `A.L ≃o B.L`
     intertwining `A.of` and `B.of`.
-/

set_option autoImplicit false

namespace GLNAuditV11

open Matrix

/-! ## Section 1: Q3 — `toGL` (L924) All 3 Call-Site Invertibility Witnesses + `Jn` (L294) -/

section ToGLWitnesses

noncomputable def toGL {n : ℕ} {A : Type} [CommRing A] (M : Matrix (Fin n) (Fin n) A) : GL (Fin n) A :=
  Classical.epsilon fun g => g.val = M

/-- Witness for `AutomorphicRepresentationsGL.tilde` (L927): `(g⁻¹).valᵀ` is unconditionally invertible. -/
theorem exists_toGL_tilde {n : ℕ} {A : Type} [CommRing A] (g : GL (Fin n) A) :
    ∃ u : GL (Fin n) A, u.val = (g⁻¹).valᵀ := by
  refine ⟨⟨(g⁻¹).valᵀ, g.valᵀ, ?_, ?_⟩, rfl⟩
  · rw [← Matrix.transpose_mul]
    have h : g.val * (g⁻¹).val = 1 := g.mul_inv
    rw [h, Matrix.transpose_one]
  · rw [← Matrix.transpose_mul]
    have h : (g⁻¹).val * g.val = 1 := g.inv_mul
    rw [h, Matrix.transpose_one]

theorem toGL_tilde_spec {n : ℕ} {A : Type} [CommRing A] (g : GL (Fin n) A) :
    (toGL (g⁻¹).valᵀ).val = (g⁻¹).valᵀ :=
  Classical.epsilon_spec (exists_toGL_tilde g)

/-- Verbatim matrix passed to `toGL` inside `AutomorphicRepresentationsGL.blk` (L937-941). -/
def blkMatrix (n : ℕ) {m j : ℕ} {A : Type} [CommRing A]
    (h : GL (Fin m) A) (x : Fin j → Fin m → A) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun a b =>
    if hb : b.val < m then
      (if ha : a.val < m then h.val ⟨a, ha⟩ ⟨b, hb⟩ else
        if hj : a.val - m < j then x ⟨a - m, hj⟩ ⟨b, hb⟩ else 0)
    else if a = b then 1 else 0

/-- Explicit block lower-triangular inverse of `blkMatrix n h x` when `m ≤ n`. -/
def blkInvMatrix (n : ℕ) {m j : ℕ} {A : Type} [CommRing A]
    (h : GL (Fin m) A) (x : Fin j → Fin m → A) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun a b =>
    if hb : b.val < m then
      (if ha : a.val < m then (h⁻¹).val ⟨a, ha⟩ ⟨b, hb⟩ else
        if hj : a.val - m < j then
          -(∑ k : Fin m, x ⟨a - m, hj⟩ k * (h⁻¹).val k ⟨b, hb⟩)
        else 0)
    else if a = b then 1 else 0

private lemma sum_fin_eq_sum_lt {n m : ℕ} {A : Type} [AddCommMonoid A] (hmn : m ≤ n)
    (f : Fin n → A) (hf : ∀ k : Fin n, ¬ k.val < m → f k = 0) :
    ∑ k : Fin n, f k = ∑ k : Fin m, f ⟨k.val, lt_of_lt_of_le k.isLt hmn⟩ := by
  have hfilt : ∑ k : Fin n, f k = ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < m), f k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k.val < m
    · simp [hk]
    · simp [hk, hf k hk]
  rw [hfilt]
  refine Finset.sum_bij (fun k hk => (⟨k.val, (Finset.mem_filter.mp hk).2⟩ : Fin m)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a _ b _ hab
    exact Fin.ext (by simpa using congrArg Fin.val hab)
  · intro k _
    refine ⟨⟨k.val, lt_of_lt_of_le k.isLt hmn⟩, ?_, Fin.ext rfl⟩
    simp [k.isLt]
  · intro _ _; rfl

/-- Witness for `AutomorphicRepresentationsGL.blk` (L938): invertible whenever `m ≤ n`
    (guaranteed at every call site by `HasPairLAndEpsilonFactors` `m < n` at L981). -/
theorem exists_toGL_blk (n : ℕ) {m j : ℕ} {A : Type} [CommRing A] (hmn : m ≤ n)
    (h : GL (Fin m) A) (x : Fin j → Fin m → A) :
    ∃ u : GL (Fin n) A, u.val = blkMatrix n h x := by
  have h_mul_inv : h.val * (h⁻¹).val = 1 := h.mul_inv
  have h_inv_mul : (h⁻¹).val * h.val = 1 := h.inv_mul
  refine ⟨⟨blkMatrix n h x, blkInvMatrix n h x, ?_, ?_⟩, rfl⟩
  · -- blkMatrix * blkInvMatrix = 1
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hb : b.val < m
    · by_cases ha : a.val < m
      · have hzero : ∀ k : Fin n, ¬ k.val < m → blkMatrix n h x a k * blkInvMatrix n h x k b = 0 := by
          intro k hk
          have hak : a ≠ k := fun heq => hk (heq ▸ ha)
          simp [blkMatrix, hk, hak]
        rw [sum_fin_eq_sum_lt hmn _ hzero]
        have hsum : ∑ k : Fin m, blkMatrix n h x a ⟨k.val, lt_of_lt_of_le k.isLt hmn⟩ *
            blkInvMatrix n h x ⟨k.val, lt_of_lt_of_le k.isLt hmn⟩ b =
            (h.val * (h⁻¹).val) ⟨a, ha⟩ ⟨b, hb⟩ := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [blkMatrix, blkInvMatrix, ha, hb, k.isLt]
        rw [hsum, h_mul_inv, Matrix.one_apply]
        by_cases hab : a = b
        · subst hab; simp
        · have hab' : (⟨a, ha⟩ : Fin m) ≠ ⟨b, hb⟩ := fun heq => hab (Fin.ext (by simpa using congrArg Fin.val heq))
          simp [hab, hab']
      · have hab : a ≠ b := fun heq => ha (heq ▸ hb)
        simp only [hab, ↓reduceIte]
        have hsplit : ∑ k : Fin n, blkMatrix n h x a k * blkInvMatrix n h x k b =
            (∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < m), blkMatrix n h x a k * blkInvMatrix n h x k b) +
            (∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ k.val < m), blkMatrix n h x a k * blkInvMatrix n h x k b) := by
          exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => k.val < m) _).symm
        rw [hsplit]
        have hsecond : ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ k.val < m),
            blkMatrix n h x a k * blkInvMatrix n h x k b =
            blkMatrix n h x a a * blkInvMatrix n h x a b := by
          rw [Finset.sum_eq_single a]
          · intro k hk hka
            have hkm : ¬ k.val < m := (Finset.mem_filter.mp hk).2
            have hak : a ≠ k := hka.symm
            simp [blkMatrix, hkm, hak]
          · intro hna
            exfalso; exact hna (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
        rw [hsecond]
        have hfirst : ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < m),
            blkMatrix n h x a k * blkInvMatrix n h x k b =
            ∑ k : Fin m, blkMatrix n h x a ⟨k.val, lt_of_lt_of_le k.isLt hmn⟩ *
              blkInvMatrix n h x ⟨k.val, lt_of_lt_of_le k.isLt hmn⟩ b := by
          refine Finset.sum_bij (fun k hk => (⟨k.val, (Finset.mem_filter.mp hk).2⟩ : Fin m)) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro u _ v _ huv; exact Fin.ext (by simpa using congrArg Fin.val huv)
          · intro k _; exact ⟨⟨k.val, lt_of_lt_of_le k.isLt hmn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩
          · intro _ _; rfl
        rw [hfirst]
        by_cases hj : a.val - m < j
        · have hterm1 : ∀ k : Fin m, blkMatrix n h x a ⟨k.val, lt_of_lt_of_le k.isLt hmn⟩ *
              blkInvMatrix n h x ⟨k.val, lt_of_lt_of_le k.isLt hmn⟩ b =
              x ⟨a.val - m, hj⟩ k * (h⁻¹).val k ⟨b.val, hb⟩ := by
            intro k
            simp [blkMatrix, blkInvMatrix, ha, hb, hj, k.isLt]
          have hterm2 : blkMatrix n h x a a * blkInvMatrix n h x a b =
              -(∑ k : Fin m, x ⟨a.val - m, hj⟩ k * (h⁻¹).val k ⟨b.val, hb⟩) := by
            simp [blkMatrix, blkInvMatrix, ha, hb, hj]
          simp_rw [hterm1, hterm2]
          exact add_neg_cancel _
        · simp [blkMatrix, blkInvMatrix, ha, hb, hj]
    · have hzero : ∀ k : Fin n, k ≠ b → blkMatrix n h x a k * blkInvMatrix n h x k b = 0 := by
        intro k hkb
        simp [blkInvMatrix, hb, hkb]
      rw [Finset.sum_eq_single b (fun k _ hkb => hzero k hkb) (fun h => absurd (Finset.mem_univ b) h)]
      simp [blkMatrix, blkInvMatrix, hb]
  · -- blkInvMatrix * blkMatrix = 1
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    by_cases hb : b.val < m
    · by_cases ha : a.val < m
      · have hzero : ∀ k : Fin n, ¬ k.val < m → blkInvMatrix n h x a k * blkMatrix n h x k b = 0 := by
          intro k hk
          have hak : a ≠ k := fun heq => hk (heq ▸ ha)
          simp [blkInvMatrix, hk, hak]
        rw [sum_fin_eq_sum_lt hmn _ hzero]
        have hsum : ∑ k : Fin m, blkInvMatrix n h x a ⟨k.val, lt_of_lt_of_le k.isLt hmn⟩ *
            blkMatrix n h x ⟨k.val, lt_of_lt_of_le k.isLt hmn⟩ b =
            ((h⁻¹).val * h.val) ⟨a, ha⟩ ⟨b, hb⟩ := by
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp [blkMatrix, blkInvMatrix, ha, hb, k.isLt]
        rw [hsum, h_inv_mul, Matrix.one_apply]
        by_cases hab : a = b
        · subst hab; simp
        · have hab' : (⟨a, ha⟩ : Fin m) ≠ ⟨b, hb⟩ := fun heq => hab (Fin.ext (by simpa using congrArg Fin.val heq))
          simp [hab, hab']
      · have hab : a ≠ b := fun heq => ha (heq ▸ hb)
        simp only [hab, ↓reduceIte]
        have hsplit : ∑ k : Fin n, blkInvMatrix n h x a k * blkMatrix n h x k b =
            (∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < m), blkInvMatrix n h x a k * blkMatrix n h x k b) +
            (∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ k.val < m), blkInvMatrix n h x a k * blkMatrix n h x k b) := by
          exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => k.val < m) _).symm
        rw [hsplit]
        have hsecond : ∑ k ∈ Finset.univ.filter (fun k : Fin n => ¬ k.val < m),
            blkInvMatrix n h x a k * blkMatrix n h x k b =
            blkInvMatrix n h x a a * blkMatrix n h x a b := by
          rw [Finset.sum_eq_single a]
          · intro k hk hka
            have hkm : ¬ k.val < m := (Finset.mem_filter.mp hk).2
            have hak : a ≠ k := hka.symm
            simp [blkInvMatrix, hkm, hak]
          · intro hna
            exfalso; exact hna (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
        rw [hsecond]
        have hfirst : ∑ k ∈ Finset.univ.filter (fun k : Fin n => k.val < m),
            blkInvMatrix n h x a k * blkMatrix n h x k b =
            ∑ k : Fin m, blkInvMatrix n h x a ⟨k.val, lt_of_lt_of_le k.isLt hmn⟩ *
              blkMatrix n h x ⟨k.val, lt_of_lt_of_le k.isLt hmn⟩ b := by
          refine Finset.sum_bij (fun k hk => (⟨k.val, (Finset.mem_filter.mp hk).2⟩ : Fin m)) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro u _ v _ huv; exact Fin.ext (by simpa using congrArg Fin.val huv)
          · intro k _; exact ⟨⟨k.val, lt_of_lt_of_le k.isLt hmn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.isLt⟩, Fin.ext rfl⟩
          · intro _ _; rfl
        rw [hfirst]
        by_cases hj : a.val - m < j
        · have hterm1 : ∀ k : Fin m, blkInvMatrix n h x a ⟨k.val, lt_of_lt_of_le k.isLt hmn⟩ *
              blkMatrix n h x ⟨k.val, lt_of_lt_of_le k.isLt hmn⟩ b =
              (-(∑ r : Fin m, x ⟨a.val - m, hj⟩ r * (h⁻¹).val r k)) * h.val k ⟨b.val, hb⟩ := by
            intro k
            simp [blkMatrix, blkInvMatrix, ha, hb, hj, k.isLt]
          have hterm2 : blkInvMatrix n h x a a * blkMatrix n h x a b =
              x ⟨a.val - m, hj⟩ ⟨b.val, hb⟩ := by
            simp [blkMatrix, blkInvMatrix, ha, hb, hj]
          simp_rw [hterm1, hterm2]
          have hrew : ∑ k : Fin m, (-(∑ r : Fin m, x ⟨a.val - m, hj⟩ r * (h⁻¹).val r k)) * h.val k ⟨b.val, hb⟩ =
              -(∑ r : Fin m, x ⟨a.val - m, hj⟩ r * ((h⁻¹).val * h.val) r ⟨b.val, hb⟩) := by
            simp_rw [neg_mul, Finset.sum_neg_distrib, Finset.sum_mul, Matrix.mul_apply, Finset.mul_sum]
            rw [Finset.sum_comm]
            congr 1
            refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => ?_
            ring
          rw [hrew, h_inv_mul]
          simp [Matrix.one_apply]
        · simp [blkMatrix, blkInvMatrix, ha, hb, hj]
    · have hzero : ∀ k : Fin n, k ≠ b → blkInvMatrix n h x a k * blkMatrix n h x k b = 0 := by
        intro k hkb
        simp [blkMatrix, hb, hkb]
      rw [Finset.sum_eq_single b (fun k _ hkb => hzero k hkb) (fun h => absurd (Finset.mem_univ b) h)]
      simp [blkMatrix, blkInvMatrix, hb]

theorem toGL_blk_spec (n : ℕ) {m j : ℕ} {A : Type} [CommRing A] (hmn : m ≤ n)
    (h : GL (Fin m) A) (x : Fin j → Fin m → A) :
    (toGL (blkMatrix n h x)).val = blkMatrix n h x :=
  Classical.epsilon_spec (exists_toGL_blk n hmn h x)

/-- Verbatim matrix passed to `toGL` inside `AutomorphicRepresentationsGL.partialLongWeylElement₂` (L943-944). -/
def partialLongWeylMatrix (n m : ℕ) (A : Type) [CommRing A] : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun a b =>
    if a.val < m then (if a = b then 1 else 0)
    else if a.val + b.val + 1 = n + m then 1 else 0

/-- Involution property: `partialLongWeylMatrix n m A` squares to `1` UNCONDITIONALLY for all `n m : ℕ`. -/
theorem partialLongWeylMatrix_sq (n m : ℕ) (A : Type) [CommRing A] :
    partialLongWeylMatrix n m A * partialLongWeylMatrix n m A = 1 := by
  ext a b
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases ha : a.val < m
  · have hzero : ∀ k : Fin n, k ≠ a →
        partialLongWeylMatrix n m A a k * partialLongWeylMatrix n m A k b = 0 := by
      intro k hka
      simp [partialLongWeylMatrix, ha, hka.symm]
    rw [Finset.sum_eq_single a (fun k _ hka => hzero k hka) (fun h => absurd (Finset.mem_univ a) h)]
    simp [partialLongWeylMatrix, ha]
  · have hlt : n + m - 1 - a.val < n := by omega
    let k₀ : Fin n := ⟨n + m - 1 - a.val, hlt⟩
    have hk₀_eq : a.val + k₀.val + 1 = n + m := by
      dsimp [k₀]; omega
    have hk₀_ge : ¬ k₀.val < m := by
      dsimp [k₀]; omega
    have hzero : ∀ k : Fin n, k ≠ k₀ →
        partialLongWeylMatrix n m A a k * partialLongWeylMatrix n m A k b = 0 := by
      intro k hk
      have hne : a.val + k.val + 1 ≠ n + m := by
        intro heq
        apply hk
        apply Fin.ext
        dsimp [k₀]; omega
      simp [partialLongWeylMatrix, ha, hne]
    rw [Finset.sum_eq_single k₀ (fun k _ hk => hzero k hk) (fun h => absurd (Finset.mem_univ k₀) h)]
    have h1 : partialLongWeylMatrix n m A a k₀ = 1 := by
      simp [partialLongWeylMatrix, ha, hk₀_eq]
    have h2 : partialLongWeylMatrix n m A k₀ b = if a = b then 1 else 0 := by
      have hiff : k₀.val + b.val + 1 = n + m ↔ a = b := by
        constructor
        · intro h
          apply Fin.ext
          dsimp [k₀] at h; omega
        · intro h
          subst h
          dsimp [k₀]; omega
      simp [partialLongWeylMatrix, hk₀_ge, hiff]
    rw [h1, h2, one_mul]

/-- Witness for `AutomorphicRepresentationsGL.partialLongWeylElement₂` (L943): unconditionally invertible. -/
theorem exists_toGL_partialLongWeyl (n m : ℕ) (A : Type) [CommRing A] :
    ∃ u : GL (Fin n) A, u.val = partialLongWeylMatrix n m A :=
  ⟨⟨partialLongWeylMatrix n m A, partialLongWeylMatrix n m A,
    partialLongWeylMatrix_sq n m A, partialLongWeylMatrix_sq n m A⟩, rfl⟩

theorem toGL_partialLongWeyl_spec (n m : ℕ) (A : Type) [CommRing A] :
    (toGL (partialLongWeylMatrix n m A)).val = partialLongWeylMatrix n m A :=
  Classical.epsilon_spec (exists_toGL_partialLongWeyl n m A)

/-- Witness for `SymplecticTransfer.Jn` (L294): anti-diagonal involution `J_n^2 = 1` unconditionally. -/
theorem exists_Jn_witness (n : ℕ) (A : Type) [CommRing A] :
    ∃ g : GL (Fin n) A, ∀ i j : Fin n, g.val i j = if j = i.rev then 1 else 0 := by
  let M : Matrix (Fin n) (Fin n) A := Matrix.of fun i j => if j = i.rev then 1 else 0
  have hsq : M * M = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hzero : ∀ k : Fin n, k ≠ i.rev → M i k * M k j = 0 := by
      intro k hk; simp [M, hk]
    rw [Finset.sum_eq_single i.rev (fun k _ hk => hzero k hk) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [M, Matrix.of_apply, ↓reduceIte, one_mul, Fin.rev_rev]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  exact ⟨⟨M, M, hsq, hsq⟩, fun _ _ => rfl⟩

end ToGLWitnesses

/-! ## Section 2: Q3 — Additional Algebraic `Classical.epsilon` Witness Proofs -/

section AdditionalEpsilonWitnesses

/-- Witness for `AutomorphicRepresentationsGL.centralCharacterNegOne` (L907):
    For ANY irreducible `ℂ`-representation of `GL ι K` (even infinite-dimensional, without Schur's lemma
    or admissibility!), `scalar ι (-1)` is central of order 2, so its `+1` and `-1` eigenspaces are
    invariant submodules summing to `⊤`, forcing `π (scalar ι (-1)) = 1 • 1` or `(-1) • 1`. -/
theorem exists_centralCharacterNegOne_of_irred
    {ι K Y : Type} [Fintype ι] [DecidableEq ι] [CommRing K]
    [AddCommGroup Y] [Module ℂ Y]
    (π : Representation ℂ (GL ι K) Y)
    (hirr : Nontrivial Y ∧ ∀ W : Submodule ℂ Y, (∀ g, ∀ y ∈ W, π g y ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∃ c : ℂ, (c = 1 ∨ c = -1) ∧ π (GeneralLinearGroup.scalar ι (-1)) = c • 1 := by
  have : Nontrivial Y := hirr.1
  let z : GL ι K := GeneralLinearGroup.scalar ι (-1)
  have hz_sq : z * z = 1 := by
    apply Units.ext
    change (Matrix.scalar ι (-1 : K)) * (Matrix.scalar ι (-1 : K)) = 1
    simp
  have hz_comm : ∀ g : GL ι K, g * z = z * g := by
    intro g
    apply Units.ext
    change g.val * Matrix.scalar ι (-1 : K) = Matrix.scalar ι (-1 : K) * g.val
    ext i j
    simp [Matrix.scalar_apply, Matrix.mul_diagonal, Matrix.diagonal_mul]
  let T : Y →ₗ[ℂ] Y := π z
  have hT_sq : ∀ y : Y, T (T y) = y := by
    intro y
    have h1 : T (T y) = (π (z * z)) y := by
      simp [T, map_mul]
    rw [h1, hz_sq, map_one]; rfl
  have hT_comm : ∀ (g : GL ι K) (y : Y), π g (T y) = T (π g y) := by
    intro g y
    have h1 : π g (T y) = (π (g * z)) y := by simp [T, map_mul]
    have h2 : T (π g y) = (π (z * g)) y := by simp [T, map_mul]
    rw [h1, h2, hz_comm g]
  let Wpos : Submodule ℂ Y :=
    { carrier := {y | T y = y}
      add_mem' := fun {a b} (ha : T a = a) (hb : T b = b) => by
        show T (a + b) = a + b
        rw [map_add, ha, hb]
      zero_mem' := by show T 0 = 0; exact map_zero T
      smul_mem' := fun c {a} (ha : T a = a) => by
        show T (c • a) = c • a
        rw [map_smul, ha] }
  let Wneg : Submodule ℂ Y :=
    { carrier := {y | T y = -y}
      add_mem' := fun {a b} (ha : T a = -a) (hb : T b = -b) => by
        show T (a + b) = -(a + b)
        rw [map_add, ha, hb, neg_add]
      zero_mem' := by show T 0 = -0; simp
      smul_mem' := fun c {a} (ha : T a = -a) => by
        show T (c • a) = -(c • a)
        rw [map_smul, ha, smul_neg] }
  have hWpos_inv : ∀ g, ∀ y ∈ Wpos, π g y ∈ Wpos := by
    intro g y hy
    change T (π g y) = π g y
    rw [← hT_comm g y]
    exact congrArg (π g) hy
  have hWneg_inv : ∀ g, ∀ y ∈ Wneg, π g y ∈ Wneg := by
    intro g y hy
    change T (π g y) = -(π g y)
    rw [← hT_comm g y, show T y = -y from hy, map_neg]
  rcases hirr.2 Wpos hWpos_inv with hpos_bot | hpos_top
  · have hneg_top : Wneg = ⊤ := by
      rcases hirr.2 Wneg hWneg_inv with hneg_bot | hneg_top
      · exfalso
        obtain ⟨y, hy⟩ := exists_ne (0 : Y)
        have hp : y + T y ∈ Wpos := by
          change T (y + T y) = y + T y
          rw [map_add, hT_sq, add_comm]
        have hn : y - T y ∈ Wneg := by
          change T (y - T y) = -(y - T y)
          rw [map_sub, hT_sq, neg_sub]
        rw [hpos_bot, Submodule.mem_bot] at hp
        rw [hneg_bot, Submodule.mem_bot] at hn
        have h2y : (2 : ℂ) • y = 0 := by
          have hsum : (y + T y) + (y - T y) = 0 := by rw [hp, hn, add_zero]
          have h2 : (2 : ℂ) • y = (y + T y) + (y - T y) := by
            rw [two_smul]; abel
          rw [h2, hsum]
        have hy0 : y = 0 := by
          have := congrArg ((2 : ℂ)⁻¹ • ·) h2y
          simpa [smul_smul] using this
        exact hy hy0
      · exact hneg_top
    refine ⟨-1, Or.inr rfl, ?_⟩
    ext y
    have hy : y ∈ Wneg := by rw [hneg_top]; trivial
    change T y = (-1 : ℂ) • y
    rw [show T y = -y from hy, neg_one_smul]
  · refine ⟨1, Or.inl rfl, ?_⟩
    ext y
    have hy : y ∈ Wpos := by rw [hpos_top]; trivial
    change T y = (1 : ℂ) • y
    rw [show T y = y from hy, one_smul]

/-- Witness for `AutomorphicRepresentationsGL.Hecke.loc` (L1641): exact unique `MonoidHom` composition. -/
theorem exists_hecke_loc_witness {G H : Type} [Group G] [Group H]
    (χ : H →* ℂˣ) (emb : G →* H) :
    ∃! c : G →* ℂˣ, ∀ x, c x = χ (emb x) :=
  ⟨χ.comp emb, fun _ => rfl, fun _ hc => MonoidHom.ext hc⟩

/-- Witness for `ShtukaTheory.complete` (L27841): every equipartition `q : Setoid Ω` on a finite
    nonempty type `Ω` admits a complementary equivalence relation `r : Setoid Ω` such that
    `x ↦ (Quotient.mk q x, Quotient.mk r x)` is bijective (`IsChart ![q, r]`). -/
theorem exists_complete_chart_of_equipartition {Ω : Type*} [Finite Ω] [Nonempty Ω]
    (q : Setoid Ω) (heq : ∀ x x' : Ω, Nat.card {y // q x y} = Nat.card {y // q x' y}) :
    ∃ r : Setoid Ω, Function.Bijective (fun x (k : Fin 2) => Quotient.mk (![q, r] k) x) := by
  classical
  let _ : Fintype Ω := Fintype.ofFinite Ω
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  let m : ℕ := Nat.card {y // q x₀ y}
  have hcard_cls : ∀ c : Quotient q, Nat.card {y : Ω // Quotient.mk q y = c} = m := by
    intro c
    obtain ⟨x, rfl⟩ := Quotient.exists_rep c
    have heqv : {y : Ω // Quotient.mk q y = Quotient.mk q x} ≃ {y : Ω // q x y} :=
      { toFun := fun ⟨y, hy⟩ => ⟨y, q.symm (Quotient.exact hy)⟩
        invFun := fun ⟨y, hy⟩ => ⟨y, Quotient.sound (q.symm hy)⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Nat.card_congr heqv]
    exact (heq x₀ x).symm
  have hex_equiv : ∀ c : Quotient q, Nonempty ({y : Ω // Quotient.mk q y = c} ≃ Fin m) := by
    intro c
    have hfin : Fintype.card {y : Ω // Quotient.mk q y = c} = Fintype.card (Fin m) := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_cls c, Nat.card_fin]
    exact ⟨Fintype.equivOfCardEq hfin⟩
  let e : ∀ c : Quotient q, {y : Ω // Quotient.mk q y = c} ≃ Fin m :=
    fun c => Classical.choice (hex_equiv c)
  have he_congr : ∀ {c₁ c₂ : Quotient q} (hc : c₁ = c₂) (z : Ω)
      (hz₁ : Quotient.mk q z = c₁) (hz₂ : Quotient.mk q z = c₂),
      e c₁ ⟨z, hz₁⟩ = e c₂ ⟨z, hz₂⟩ := by
    intro c₁ c₂ hc z hz₁ hz₂
    subst hc
    rfl
  let idx : Ω → Fin m := fun x => e (Quotient.mk q x) ⟨x, rfl⟩
  let r : Setoid Ω := Setoid.ker idx
  refine ⟨r, ?_, ?_⟩
  · intro x y hxy
    have hq : Quotient.mk q x = Quotient.mk q y := by
      simpa using congrFun hxy 0
    have hr : Quotient.mk r x = Quotient.mk r y := by
      simpa using congrFun hxy 1
    have hidx : idx x = idx y := Quotient.exact hr
    have hsub : (⟨x, rfl⟩ : {z : Ω // Quotient.mk q z = Quotient.mk q x}) = ⟨y, hq.symm⟩ := by
      apply (e (Quotient.mk q x)).injective
      change idx x = e (Quotient.mk q x) ⟨y, hq.symm⟩
      rw [hidx]
      exact he_congr hq.symm y rfl hq.symm
    exact congrArg Subtype.val hsub
  · intro f
    let c₀ : Quotient q := f 0
    let c₁ : Quotient r := f 1
    obtain ⟨y₁, hy₁⟩ := Quotient.exists_rep c₁
    let j : Fin m := idx y₁
    let x_sub : {z : Ω // Quotient.mk q z = c₀} := (e c₀).symm j
    refine ⟨x_sub.val, ?_⟩
    funext k
    fin_cases k
    · simpa [c₀] using x_sub.property
    · change Quotient.mk r x_sub.val = c₁
      rw [← hy₁]
      apply Quotient.sound
      change idx x_sub.val = idx y₁
      dsimp [idx]
      rw [he_congr x_sub.property x_sub.val rfl x_sub.property]
      simp [x_sub, j, idx]

end AdditionalEpsilonWitnesses

/-! ## Section 3: Q4 — `SymplecticTransfer.glMeas` (`borel`) vs Mathlib `Units.instMeasurableSpace` -/

section GLMeasComparison

/-- `Units.val : GL (Fin n) K → Matrix (Fin n) (Fin n) K` is a topological embedding (`IsInducing`)
    for any topological field `K` (including `ℝ`, `ℂ`, and `v.adicCompletion F`), because matrix
    inversion `M ↦ (det M)⁻¹ • adjugate M` is continuous on `GL (Fin n) K`. -/
theorem isInducing_units_val_GL (n : ℕ) (K : Type) [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [ContinuousInv₀ K] :
    Topology.IsInducing (Units.val : GL (Fin n) K → Matrix (Fin n) (Fin n) K) := by
  have hcont_inv_of_val : Continuous (fun M : {M : Matrix (Fin n) (Fin n) K // M.det ≠ 0} =>
      (M.1.det)⁻¹ • M.1.adjugate) := by
    have hval : Continuous (fun M : {M : Matrix (Fin n) (Fin n) K // M.det ≠ 0} => M.1) :=
      continuous_subtype_val
    have hdet : Continuous (fun M : {M : Matrix (Fin n) (Fin n) K // M.det ≠ 0} => M.1.det) :=
      hval.matrix_det
    have hdet_inv : Continuous (fun M : {M : Matrix (Fin n) (Fin n) K // M.det ≠ 0} => (M.1.det)⁻¹) :=
      hdet.inv₀ (fun M => M.2)
    have hadj : Continuous (fun M : {M : Matrix (Fin n) (Fin n) K // M.det ≠ 0} => M.1.adjugate) :=
      hval.matrix_adjugate
    exact hdet_inv.smul hadj
  rw [Topology.isInducing_iff]
  apply le_antisymm
  · exact Units.continuous_val.le_induced
  · have h_embed_eq : Units.instTopologicalSpaceUnits =
        TopologicalSpace.induced (Units.embedProduct (Matrix (Fin n) (Fin n) K)) inferInstance := rfl
    rw [h_embed_eq, ← continuous_iff_le_induced]
    let _ : TopologicalSpace (GL (Fin n) K) := TopologicalSpace.induced Units.val inferInstance
    have hval_c : @Continuous (GL (Fin n) K) (Matrix (Fin n) (Fin n) K)
        (TopologicalSpace.induced Units.val inferInstance) inferInstance Units.val :=
      continuous_induced_dom
    have hsub_c : @Continuous (GL (Fin n) K) {M : Matrix (Fin n) (Fin n) K // M.det ≠ 0}
        (TopologicalSpace.induced Units.val inferInstance) inferInstance
        (fun u => ⟨u.val, (Matrix.isUnit_iff_isUnit_det u.val).mp u.isUnit |>.ne_zero⟩) :=
      hval_c.subtype_mk _
    have hinv_c : @Continuous (GL (Fin n) K) (Matrix (Fin n) (Fin n) K)
        (TopologicalSpace.induced Units.val inferInstance) inferInstance (fun u => u.inv) := by
      refine (hcont_inv_of_val.comp hsub_c).congr fun u => ?_
      have hdet_ne : u.val.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det u.val).mp u.isUnit |>.ne_zero
      have hmul : ((u.val.det)⁻¹ • u.val.adjugate) * u.val = 1 := by
        rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hdet_ne, one_smul]
      calc (u.val.det)⁻¹ • u.val.adjugate
          = ((u.val.det)⁻¹ • u.val.adjugate) * (u.val * u.inv) := by rw [u.val_inv, Matrix.mul_one]
        _ = (((u.val.det)⁻¹ • u.val.adjugate) * u.val) * u.inv := by rw [Matrix.mul_assoc]
        _ = u.inv := by rw [hmul, Matrix.one_mul]
    have hop_c : @Continuous (GL (Fin n) K) (Matrix (Fin n) (Fin n) K)ᵐᵒᵖ
        (TopologicalSpace.induced Units.val inferInstance) inferInstance (fun u => MulOpposite.op u.inv) :=
      MulOpposite.continuous_op.comp hinv_c
    exact hval_c.prodMk hop_c

/-- **Core Q4 Theorem:** On `GL (Fin n) K` for any second-countable topological field `K` with
    `BorelSpace K` (covering `ℝ`, `ℂ`, and `v.adicCompletion F` with `borel _`),
    `SymplecticTransfer.glMeas` (`borel (GL (Fin n) K)`) is **propositionally equal** as a
    σ-algebra to Mathlib's `Units.instMeasurableSpace` (`comap Units.val`)! -/
theorem borel_GL_eq_units_instMeasurableSpace (n : ℕ) (K : Type) [Field K] [TopologicalSpace K]
    [IsTopologicalRing K] [ContinuousInv₀ K] [SecondCountableTopology K]
    [mK : MeasurableSpace K] [BorelSpace K] :
    borel (GL (Fin n) K) = @Units.instMeasurableSpace (Matrix (Fin n) (Fin n) K) _ inferInstance := by
  have hind := isInducing_units_val_GL n K
  have hmat_borel : (inferInstance : MeasurableSpace (Matrix (Fin n) (Fin n) K)) =
      borel (Matrix (Fin n) (Fin n) K) :=
    (inferInstance : BorelSpace (Matrix (Fin n) (Fin n) K)).measurable_eq
  change borel (GL (Fin n) K) =
    MeasurableSpace.comap Units.val (inferInstance : MeasurableSpace (Matrix (Fin n) (Fin n) K))
  rw [hmat_borel]
  have hbc := @borel_comap (GL (Fin n) K) (Matrix (Fin n) (Fin n) K) Units.val inferInstance
  rw [← hind.eq_induced] at hbc
  exact hbc

/-- `SymplecticTransfer.glMeas` (`borel _`) immediately yields `BorelSpace (GL ι A)` for EVERY
    topological commutative ring `A` (including `AdeleRing (𝓞 F) F`). -/
theorem glMeas_borelSpace {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [TopologicalSpace A] :
    @BorelSpace (GL ι A) inferInstance (borel (GL ι A)) :=
  @BorelSpace.mk (GL ι A) inferInstance (borel (GL ι A)) rfl

end GLMeasComparison

/-! ## Section 4: Q5 — `Cover.Compl` (L29052) Complete Downstream Transport Closure -/

section CoverComplTransport

/-- Verbatim copy of `GaussianFoundations.RankLattice` (L10329-10333). -/
class AuditRankLattice (α : Type*) [Lattice α] [OrderBot α] where
  rk : α → ℝ
  rk_bot : rk ⊥ = 0
  rk_sup_add_inf (a b : α) : rk (a ⊔ b) + rk (a ⊓ b) = rk a + rk b
  rk_strictMono : StrictMono rk

/-- Verbatim copy of `GaussianFoundations.Flag.Map` (L11961-11966). -/
structure AuditFlagMap (α β : Type*) [Lattice α] [BoundedOrder α] [AuditRankLattice α]
    [Lattice β] [BoundedOrder β] [AuditRankLattice β] where
  toFun : α → β
  mono' : Monotone toFun
  bot' : toFun ⊥ = ⊥
  top' : toFun ⊤ = ⊤
  bound' : ∃ C : ℝ, ∀ a b, a ≤ b → AuditRankLattice.rk (toFun b) - AuditRankLattice.rk (toFun a) ≤
    C * (AuditRankLattice.rk b - AuditRankLattice.rk a)

/-- Verbatim copy of `GaussianFoundations.Flag.Map.IsEmb` (L14193-14197). -/
structure AuditFlagMap.IsEmb {α β : Type*} [Lattice α] [BoundedOrder α] [AuditRankLattice α]
    [Lattice β] [BoundedOrder β] [AuditRankLattice β] (f : AuditFlagMap α β) : Prop where
  rk_eq (a : α) : AuditRankLattice.rk (f.toFun a) = AuditRankLattice.rk a
  inf (a b : α) : f.toFun (a ⊓ b) = f.toFun a ⊓ f.toFun b

/-- Any rank-preserving order-isomorphism `φ : α ≃o β` induces an `AuditFlagMap` satisfying `IsEmb`. -/
def flagMapOfRankOrderIso {α β : Type*} [Lattice α] [BoundedOrder α] [AuditRankLattice α]
    [Lattice β] [BoundedOrder β] [AuditRankLattice β]
    (φ : α ≃o β) (hrk : ∀ a, AuditRankLattice.rk (φ a) = AuditRankLattice.rk a) :
    AuditFlagMap α β where
  toFun := φ
  mono' := φ.monotone
  bot' := φ.map_bot
  top' := φ.map_top
  bound' := ⟨1, fun a b _ => by simp [hrk]⟩

lemma flagMapOfRankOrderIso_isEmb {α β : Type*} [Lattice α] [BoundedOrder α] [AuditRankLattice α]
    [Lattice β] [BoundedOrder β] [AuditRankLattice β]
    (φ : α ≃o β) (hrk : ∀ a, AuditRankLattice.rk (φ a) = AuditRankLattice.rk a) :
    (flagMapOfRankOrderIso φ hrk).IsEmb where
  rk_eq := hrk
  inf a b := φ.map_inf a b

/-- Composition of `AuditFlagMap`s preserves `IsEmb`. -/
def AuditFlagMap.comp {α β γ : Type*} [Lattice α] [BoundedOrder α] [AuditRankLattice α]
    [Lattice β] [BoundedOrder β] [AuditRankLattice β]
    [Lattice γ] [BoundedOrder γ] [AuditRankLattice γ]
    (g : AuditFlagMap β γ) (f : AuditFlagMap α β) : AuditFlagMap α γ where
  toFun := g.toFun ∘ f.toFun
  mono' := g.mono'.comp f.mono'
  bot' := by simp [f.bot', g.bot']
  top' := by simp [f.top', g.top']
  bound' := by
    obtain ⟨Cg, hCg⟩ := g.bound'
    obtain ⟨Cf, hCf⟩ := f.bound'
    refine ⟨max Cg 0 * max Cf 0, fun a b hab => ?_⟩
    have hf_le : f.toFun a ≤ f.toFun b := f.mono' hab
    have h1 := hCg (f.toFun a) (f.toFun b) hf_le
    have h2 := hCf a b hab
    have hrf_nonneg : 0 ≤ AuditRankLattice.rk (f.toFun b) - AuditRankLattice.rk (f.toFun a) := by
      have : AuditRankLattice.rk (f.toFun a) ≤ AuditRankLattice.rk (f.toFun b) :=
        AuditRankLattice.rk_strictMono.monotone hf_le
      linarith
    have hra_nonneg : 0 ≤ AuditRankLattice.rk b - AuditRankLattice.rk a := by
      have : AuditRankLattice.rk a ≤ AuditRankLattice.rk b :=
        AuditRankLattice.rk_strictMono.monotone hab
      linarith
    calc AuditRankLattice.rk (g.toFun (f.toFun b)) - AuditRankLattice.rk (g.toFun (f.toFun a))
        ≤ Cg * (AuditRankLattice.rk (f.toFun b) - AuditRankLattice.rk (f.toFun a)) := h1
      _ ≤ max Cg 0 * (AuditRankLattice.rk (f.toFun b) - AuditRankLattice.rk (f.toFun a)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) hrf_nonneg
      _ ≤ max Cg 0 * (Cf * (AuditRankLattice.rk b - AuditRankLattice.rk a)) :=
          mul_le_mul_of_nonneg_left h2 (le_max_right _ _)
      _ ≤ max Cg 0 * (max Cf 0 * (AuditRankLattice.rk b - AuditRankLattice.rk a)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left _ _) hra_nonneg) (le_max_right _ _)
      _ = max Cg 0 * max Cf 0 * (AuditRankLattice.rk b - AuditRankLattice.rk a) := by ring

lemma AuditFlagMap.comp_isEmb {α β γ : Type*} [Lattice α] [BoundedOrder α] [AuditRankLattice α]
    [Lattice β] [BoundedOrder β] [AuditRankLattice β]
    [Lattice γ] [BoundedOrder γ] [AuditRankLattice γ]
    {g : AuditFlagMap β γ} {f : AuditFlagMap α β} (hg : g.IsEmb) (hf : f.IsEmb) :
    (g.comp f).IsEmb where
  rk_eq a := (hg.rk_eq (f.toFun a)).trans (hf.rk_eq a)
  inf a b := by
    change g.toFun (f.toFun (a ⊓ b)) = g.toFun (f.toFun a) ⊓ g.toFun (f.toFun b)
    rw [hf.inf, hg.inf]

/-- **Complete Closure of `@itzikgolo`'s Open Question on Q5 (`Cover.Compl`, L29052):**
    Given ANY two completions `LA`, `LB` related by a rank-preserving order-isomorphism `φ : LA ≃o LB`
    intertwining `ofA` and `ofB` (as proved by `@itzikgolo`'s `Cover.completion_unique`), the sole
    terminal downstream predicate `HeightedPlaceSystem.In.red_eq` (L29260) is **logically equivalent (`↔`)**
    for `LA` and `LB`! No downstream construction in `Challenge.lean` can distinguish two `Completes v`
    witnesses. -/
theorem cover_compl_red_eq_transport
    {V LA LB R Xdom : Type*}
    [Lattice LA] [BoundedOrder LA] [AuditRankLattice LA]
    [Lattice LB] [BoundedOrder LB] [AuditRankLattice LB]
    [Lattice R] [BoundedOrder R] [AuditRankLattice R]
    (ofA : V → LA) (ofB : V → LB)
    (φ : LA ≃o LB) (hφ_of : ∀ x, φ (ofA x) = ofB x)
    (hφ_rk : ∀ a, AuditRankLattice.rk (φ a) = AuditRankLattice.rk a)
    (varMap : Xdom → V) (wRedSub : Xdom → R) :
    (∃ e : AuditFlagMap R LA, e.IsEmb ∧ ∀ X, e.toFun (wRedSub X) = ofA (varMap X)) ↔
    (∃ e : AuditFlagMap R LB, e.IsEmb ∧ ∀ X, e.toFun (wRedSub X) = ofB (varMap X)) := by
  have hφ_symm_rk : ∀ b, AuditRankLattice.rk (φ.symm b) = AuditRankLattice.rk b := fun b => by
    have := hφ_rk (φ.symm b)
    simpa using this.symm
  have hφ_symm_of : ∀ x, φ.symm (ofB x) = ofA x := fun x => by
    rw [← hφ_of x, φ.symm_apply_apply]
  constructor
  · rintro ⟨e, he_emb, he_eq⟩
    refine ⟨(flagMapOfRankOrderIso φ hφ_rk).comp e,
      AuditFlagMap.comp_isEmb (flagMapOfRankOrderIso_isEmb φ hφ_rk) he_emb, fun X => ?_⟩
    change φ (e.toFun (wRedSub X)) = ofB (varMap X)
    rw [he_eq X, hφ_of]
  · rintro ⟨e, he_emb, he_eq⟩
    refine ⟨(flagMapOfRankOrderIso φ.symm hφ_symm_rk).comp e,
      AuditFlagMap.comp_isEmb (flagMapOfRankOrderIso_isEmb φ.symm hφ_symm_rk) he_emb, fun X => ?_⟩
    change φ.symm (e.toFun (wRedSub X)) = ofA (varMap X)
    rw [he_eq X, hφ_symm_of]

end CoverComplTransport

#print axioms exists_toGL_tilde
#print axioms toGL_tilde_spec
#print axioms exists_toGL_blk
#print axioms toGL_blk_spec
#print axioms exists_toGL_partialLongWeyl
#print axioms toGL_partialLongWeyl_spec
#print axioms exists_Jn_witness
#print axioms exists_centralCharacterNegOne_of_irred
#print axioms exists_hecke_loc_witness
#print axioms exists_complete_chart_of_equipartition
#print axioms isInducing_units_val_GL
#print axioms borel_GL_eq_units_instMeasurableSpace
#print axioms glMeas_borelSpace
#print axioms cover_compl_red_eq_transport

end GLNAuditV11

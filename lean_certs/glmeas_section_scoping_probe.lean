import Mathlib
import Lean

/-!
# Live Lean v4.34.1 Elaborator Probe — Q4 (`SymplecticTransfer.glMeas`, L78)
Read-only probe against `Mathlib @ d13f23b7` verifying:
1. Mathlib baseline synthesis (NO custom instances): fails on `v.adicCompletion F`,
   `AdeleRing (𝓞 F) F`, `GL (Fin n) (v.adicCompletion F)`, `GL (Fin n) (AdeleRing (𝓞 F) F)`,
   and `BorelSpace (GL (Fin n) ℝ)`; synthesizes `Units.instMeasurableSpace` on `GL (Fin n) ℝ`.
2. `SymplecticTransfer.glMeas` (L78, `borel _`) & `fvMeas` (L180, `borel _`) synthesis behavior.
3. Exact Lean v4.34.1 section-scoping semantics of `attribute [-instance] SymplecticTransfer.glMeas`
   across separate `section ... end` blocks (mirroring L1275, L7992, L15507, L19655, L20238):
   `attribute [-instance]` is section-scoped and restores `glMeas` upon `end`.
4. Local replacement inside L20238 + L20259 (`local instance borelG := borel _`).
-/

open NumberField IsDedekindDomain Matrix MeasureTheory Lean Meta Elab Command

syntax "#try_synth " term : command

elab_rules : command
  | `(#try_synth $t:term) => do
    Command.runTermElabM fun _xs => do
      let e ← Term.elabType t
      forallTelescope e fun _ body => do
        match ← trySynthInstance body with
        | .some inst => IO.println s!"[SYNTH OK]   {← ppExpr body}  ==>  {← ppExpr inst}"
        | .none      => IO.println s!"[SYNTH NONE] {← ppExpr body}  ==>  FAILED (no instance)"
        | .undef     => IO.println s!"[SYNTH UNDEF] {← ppExpr body}"

section Probe1_MathlibDefaults

#eval IO.println "=== PROBE 1: MATHLIB @ d13f23b7 DEFAULTS (NO CUSTOM INSTANCES) ==="
section
variable (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
#try_synth TopologicalSpace (GL (Fin n) ℝ)
#try_synth TopologicalSpace (GL (Fin n) (v.adicCompletion F))
#try_synth TopologicalSpace (GL (Fin n) (AdeleRing (𝓞 F) F))
#try_synth MeasurableSpace (GL (Fin n) ℝ)
#try_synth BorelSpace (GL (Fin n) ℝ)
#try_synth MeasurableSpace (v.adicCompletion F)
#try_synth MeasurableSpace (AdeleRing (𝓞 F) F)
#try_synth MeasurableSpace (GL (Fin n) (v.adicCompletion F))
#try_synth MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F))
end

end Probe1_MathlibDefaults

section Probe2_ChallengeMirror
noncomputable section

namespace MirrorSymplecticTransfer
instance (priority := high) glMeas {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [TopologicalSpace A] :
    MeasurableSpace (GL ι A) := borel _
instance (priority := high) fvMeas {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) :
    MeasurableSpace (v.adicCompletion F) := borel _
end MirrorSymplecticTransfer

#eval IO.println "=== PROBE 2: WITH SymplecticTransfer.glMeas & fvMeas ACTIVE ==="
section ActiveBefore1275
variable (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
#try_synth MeasurableSpace (v.adicCompletion F)
#try_synth MeasurableSpace (GL (Fin n) (v.adicCompletion F))
#try_synth MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F))
#try_synth MeasurableSpace (GL (Fin n) ℝ)
end ActiveBefore1275

section MirrorL1275
attribute [-instance] MirrorSymplecticTransfer.fvMeas MirrorSymplecticTransfer.glMeas
#eval IO.println "=== PROBE 3a: INSIDE L1275 attribute [-instance] SECTION ==="
variable (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
#try_synth MeasurableSpace (GL (Fin n) ℝ)
#try_synth MeasurableSpace (GL (Fin n) (v.adicCompletion F))
#try_synth MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F))
end MirrorL1275

section AfterL1275
#eval IO.println "=== PROBE 3b: IMMEDIATELY AFTER L1275 section `end` (AUTO-RESTORED!) ==="
variable (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)) (n : ℕ)
#try_synth MeasurableSpace (GL (Fin n) (v.adicCompletion F))
#try_synth MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F))
#try_synth MeasurableSpace (GL (Fin n) ℝ)
end AfterL1275

section MirrorL20238
attribute [-instance] MirrorSymplecticTransfer.glMeas
variable (F : Type) [Field F] [NumberField F] (n : ℕ)
local instance borelG : MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F)) := borel _
#eval IO.println "=== PROBE 3c: INSIDE L20238 + L20259 local borelG SECTION ==="
#try_synth MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F))
end MirrorL20238

section AfterL20238
#eval IO.println "=== PROBE 3d: IMMEDIATELY AFTER L20238 section `end` (AUTO-RESTORED!) ==="
variable (F : Type) [Field F] [NumberField F] (n : ℕ)
#try_synth MeasurableSpace (GL (Fin n) (AdeleRing (𝓞 F) F))
end AfterL20238

end
end Probe2_ChallengeMirror

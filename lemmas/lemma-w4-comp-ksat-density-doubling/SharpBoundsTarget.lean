import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w4_comp_ksat_density_doubling_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w4_comp_ksat_density_doubling_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w4-comp-ksat-density-doubling`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w4-comp-ksat-density-doubling/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Random k-SAT First-Moment Density Doubles Each Arity Step. -/
noncomputable def lemma_w4_comp_ksat_density_doubling_spec : Prop :=
  ∀ k : ℕ, ((2 : ℝ) ^ (k + 1)) * Real.log 2 = 2 * (((2 : ℝ) ^ k) * Real.log 2)

theorem target_lemma : lemma_w4_comp_ksat_density_doubling_spec := by
  intro k
  rw [pow_succ]
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

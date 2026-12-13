import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w10_chernoff_mult_at_0_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w10_chernoff_mult_at_0_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-chernoff-mult-at-0`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-chernoff-mult-at-0/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Multiplicative Chernoff Base at δ = 0 Equals 1. -/
noncomputable def lemma_w10_chernoff_mult_at_0_spec : Prop :=
  Real.exp 0 / ((1 + (0 : ℝ)) ^ (1 + (0 : ℝ))) = 1

theorem target_lemma : lemma_w10_chernoff_mult_at_0_spec := by
  unfold lemma_w10_chernoff_mult_at_0_spec
  simp only [Real.exp_zero,add_zero,Real.one_rpow,div_one]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

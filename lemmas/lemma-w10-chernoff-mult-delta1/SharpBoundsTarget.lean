import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w10_chernoff_mult_delta1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w10_chernoff_mult_delta1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-chernoff-mult-delta1`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-chernoff-mult-delta1/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Multiplicative Chernoff Base at δ = 1 Equals e/4. -/
noncomputable def lemma_w10_chernoff_mult_delta1_spec : Prop :=
  Real.exp 1 / ((1 + (1 : ℝ)) ^ (1 + (1 : ℝ))) = Real.exp 1 / 4

theorem target_lemma : lemma_w10_chernoff_mult_delta1_spec := by
  unfold lemma_w10_chernoff_mult_delta1_spec
  rw [show (1+(1:ℝ)) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  norm_num

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

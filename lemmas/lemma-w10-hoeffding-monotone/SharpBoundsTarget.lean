import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w10_hoeffding_monotone_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w10_hoeffding_monotone_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-hoeffding-monotone`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-hoeffding-monotone/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Hoeffding Tail Monotone Decay in Sample Size n. -/
noncomputable def lemma_w10_hoeffding_monotone_spec : Prop :=
  ∀ n : ℕ, 2 * Real.exp (-2 * ((n + 1 : ℕ) : ℝ) * ((1 / 4 : ℝ) ^ 2)) ≤ 2 * Real.exp (-2 * (n : ℝ) * ((1 / 4 : ℝ) ^ 2))

theorem target_lemma : lemma_w10_hoeffding_monotone_spec := by
  intro n
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
  rw [Nat.cast_add, Nat.cast_one]
  linarith

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

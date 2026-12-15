import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w10_hoeffding_le_two_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w10_hoeffding_le_two_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-hoeffding-le-two`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-hoeffding-le-two/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Hoeffding Bound Upper Cap ≤ 2. -/
noncomputable def lemma_w10_hoeffding_le_two_spec : Prop :=
  ∀ n : ℕ, 2 * Real.exp (-2 * (n : ℝ) * ((1 / 4 : ℝ) ^ 2)) ≤ 2

theorem target_lemma : lemma_w10_hoeffding_le_two_spec := by
  intro n
  have h : Real.exp (-2 * (n : ℝ) * ((1 / 4 : ℝ) ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [(show (0 : ℝ) ≤ (n : ℝ) by positivity)])
  exact (mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2)).trans_eq (mul_one _)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

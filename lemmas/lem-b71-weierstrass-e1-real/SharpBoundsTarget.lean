import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lem_b71_weierstrass_e1_real_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lem_b71_weierstrass_e1_real_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lem-b71-weierstrass-e1-real`) OR PR to https://github.com/crowdsharp/slices under lemmas/lem-b71-weierstrass-e1-real/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Weierstrass Factor Inequality: (1 - x) e^x ≤ 1 for All x ∈ ℝ -/
noncomputable def lem_b71_weierstrass_e1_real_spec : Prop :=
  ∀ x : ℝ, (1 - x) * Real.exp x ≤ 1

theorem target_lemma : lem_b71_weierstrass_e1_real_spec := by
  intro x
  have h : 1-x ≤ Real.exp (-x) := by
    simpa only [sub_eq_add_neg,add_comm] using Real.add_one_le_exp (-x)
  exact (mul_le_mul_of_nonneg_right h (Real.exp_pos x).le).trans_eq
    (by rw [← Real.exp_add,neg_add_cancel,Real.exp_zero])

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

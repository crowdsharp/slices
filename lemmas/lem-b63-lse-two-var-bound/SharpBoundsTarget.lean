/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lem_b63_lse_two_var_bound/ -/

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- 2-Variable Log-Sum-Exp Bound: exp(x) + exp(y) ≤ 2 exp(max(x, y)) -/
noncomputable def lem_b63_lse_two_var_bound_spec : Prop :=
  ∀ x y : ℝ, Real.exp (max x y) ≤ Real.exp x + Real.exp y ∧ Real.exp x + Real.exp y ≤ 2 * Real.exp (max x y)

theorem target_lemma : lem_b63_lse_two_var_bound_spec := by
  intro x y
  constructor
  · rcases le_total x y with h | h
    · rw [max_eq_right h]
      linarith only [Real.exp_pos x]
    · rw [max_eq_left h]
      linarith only [Real.exp_pos y]
  · have hx := Real.exp_le_exp.mpr (le_max_left x y)
    have hy := Real.exp_le_exp.mpr (le_max_right x y)
    linarith only [hx, hy]

#print axioms target_lemma

end CrowdSharp.Lemmas

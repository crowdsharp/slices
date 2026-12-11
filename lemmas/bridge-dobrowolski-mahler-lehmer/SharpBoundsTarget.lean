import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Non-triviality of Dobrowolski's lower-bound term: for d ≥ 3 and c > 0, 1 + c (log log d / log d)³ > 1. -/
def bridge_dobrowolski_pos_spec : Prop :=
  ∀ (c d : ℝ), 0 < c → Real.exp (Real.exp 1) ≤ d →
    1 < 1 + c * (Real.log (Real.log d) / Real.log d) ^ 3

theorem target_lemma : bridge_dobrowolski_pos_spec := by
  intro c d hc hd
  have hl := Real.log_le_log (Real.exp_pos _) hd
  rw [Real.log_exp] at hl
  have h₁ : 1 < Real.log d := (Real.one_lt_exp_iff.mpr (by norm_num : (0:ℝ)<1)).trans_le hl
  exact lt_add_of_pos_right _ (mul_pos hc (pow_pos (div_pos (Real.log_pos h₁) (zero_lt_one.trans h₁)) 3))

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

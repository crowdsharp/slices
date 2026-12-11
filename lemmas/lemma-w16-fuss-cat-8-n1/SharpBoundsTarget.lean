import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- C^(8)_1 = 1 -/
noncomputable def lemma_w16_fuss_cat_8_n1_spec : Prop :=
  ((Nat.choose 8 1) : ℝ) / (8 : ℝ) = 1

theorem target_lemma : lemma_w16_fuss_cat_8_n1_spec := by
  norm_num [lemma_w16_fuss_cat_8_n1_spec]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

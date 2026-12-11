import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- 7-Simplex n=2 = 8 -/
noncomputable def lemma_w16_simplex_d7_n2_spec : Prop :=
  ((Nat.choose 8 7) : ℝ) = 8

theorem target_lemma : lemma_w16_simplex_d7_n2_spec := by
  unfold lemma_w16_simplex_d7_n2_spec
  norm_num [Nat.choose_eq_descFactorial_div_factorial]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

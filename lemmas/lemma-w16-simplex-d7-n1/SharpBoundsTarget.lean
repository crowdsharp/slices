import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- 7-Simplex n=1 = 1 -/
noncomputable def lemma_w16_simplex_d7_n1_spec : Prop :=
  ((Nat.choose 7 7) : ℝ) = 1

theorem target_lemma : lemma_w16_simplex_d7_n1_spec := by
  unfold lemma_w16_simplex_d7_n1_spec
  norm_num [Nat.choose_eq_descFactorial_div_factorial]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- dim RM(3, 3) = 2^3 -/
noncomputable def lemma_w13_rm_dim_r3_base_spec : Prop :=
  ∑ i ∈ Finset.range (3 + 1), ((Nat.choose 3 i) : ℝ) = (2 : ℝ) ^ 3

theorem target_lemma : lemma_w13_rm_dim_r3_base_spec := by
  unfold lemma_w13_rm_dim_r3_base_spec
  norm_num [Finset.sum_range_succ,Nat.choose_eq_descFactorial_div_factorial]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum.NatFactorial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

namespace CrowdSharp.Lemmas

/-- dim RM(3, m) ≤ 2^m -/
noncomputable def lemma_w13_rm_dim_r3_le_2m_spec : Prop :=
  ∀ n : ℕ, (∑ i ∈ Finset.range (3 + 1), ((Nat.choose n i) : ℝ)) ≤ (2 : ℝ) ^ n

theorem target_lemma : lemma_w13_rm_dim_r3_le_2m_spec := by
  intro n
  by_cases hn : 3 ≤ n
  · have h : (∑ i ∈ Finset.range (3+1), n.choose i) ≤ 2^n := by
      rw [← Nat.sum_range_choose n]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => Nat.zero_le _)
    exact_mod_cast h
  · have small : n < 3 := by omega
    interval_cases n <;> norm_num [Finset.sum_range_succ,Nat.choose_eq_descFactorial_div_factorial]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

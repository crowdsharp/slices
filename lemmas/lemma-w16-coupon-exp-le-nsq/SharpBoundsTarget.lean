import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- E[T_n] ≤ n² -/
noncomputable def lemma_w16_coupon_exp_le_nsq_spec : Prop :=
  ∀ n : ℕ, (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ≤ (n : ℝ) ^ 2

theorem target_lemma : lemma_w16_coupon_exp_le_nsq_spec := by
  intro n
  have h : (∑ k ∈ Finset.Icc 1 n, (1:ℝ)/(k:ℝ)) ≤ ∑ _ ∈ Finset.Icc 1 n, (1:ℝ) := by
    apply Finset.sum_le_sum
    intro k hk
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    simpa using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hk1
  have hsum : (∑ k ∈ Finset.Icc 1 n, (1:ℝ)/(k:ℝ)) ≤ n := by simpa using h
  simpa [sq] using mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α:=ℝ) n)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

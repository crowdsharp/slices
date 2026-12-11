import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Centered Pentagonal Numbers C₅(n) > 0 -/
noncomputable def lemma_w16_centered_pent_pos_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 0 < (5 * (n : ℝ) * ((n : ℝ) - 1) / 2 + 1)

theorem target_lemma : lemma_w16_centered_pent_pos_spec := by
  have low (k : ℕ) (hk : 1 ≤ k) : (1:ℝ) ≤ 5*(k:ℝ)*((k:ℝ)-1)/2+1 := by
    have h : (1:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sub_nonneg.mpr h),sq_nonneg ((k:ℝ)-1)]
  intro n hn
  exact lt_of_lt_of_le zero_lt_one (low n hn)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

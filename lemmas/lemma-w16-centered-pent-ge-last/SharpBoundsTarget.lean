import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Centered Pentagonal Numbers C₅(n) Sum ≥ Last Term -/
noncomputable def lemma_w16_centered_pent_ge_last_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → (5 * (n : ℝ) * ((n : ℝ) - 1) / 2 + 1) ≤ ∑ k ∈ Finset.Icc 1 n, (5 * (k : ℝ) * ((k : ℝ) - 1) / 2 + 1)

theorem target_lemma : lemma_w16_centered_pent_ge_last_spec := by
  have low (k : ℕ) (hk : 1 ≤ k) : (1:ℝ) ≤ 5*(k:ℝ)*((k:ℝ)-1)/2+1 := by
    have h : (1:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sub_nonneg.mpr h),sq_nonneg ((k:ℝ)-1)]
  intro n hn
  exact Finset.single_le_sum (fun k hk => (zero_le_one.trans (low k (Finset.mem_Icc.mp hk).1))) (Finset.mem_Icc.mpr ⟨hn,le_rfl⟩)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

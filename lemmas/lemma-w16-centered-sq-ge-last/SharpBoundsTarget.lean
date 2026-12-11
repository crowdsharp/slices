import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Centered Square Numbers C₄(n) Sum ≥ Last Term -/
noncomputable def lemma_w16_centered_sq_ge_last_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → ((n : ℝ) ^ 2 + ((n : ℝ) - 1) ^ 2) ≤ ∑ k ∈ Finset.Icc 1 n, ((k : ℝ) ^ 2 + ((k : ℝ) - 1) ^ 2)

theorem target_lemma : lemma_w16_centered_sq_ge_last_spec := by
  have low (k : ℕ) (hk : 1 ≤ k) : (1:ℝ) ≤ (k:ℝ)^2+((k:ℝ)-1)^2 := by
    have h : (1:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sub_nonneg.mpr h),sq_nonneg ((k:ℝ)-1)]
  intro n hn
  exact Finset.single_le_sum (fun k hk => (zero_le_one.trans (low k (Finset.mem_Icc.mp hk).1))) (Finset.mem_Icc.mpr ⟨hn,le_rfl⟩)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

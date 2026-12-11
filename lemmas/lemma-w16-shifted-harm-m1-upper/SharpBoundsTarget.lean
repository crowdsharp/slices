import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Shifted H (m=1) ≤ n/2 -/
noncomputable def lemma_w16_shifted_harm_m1_upper_spec : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (((k + 1) : ℝ)) ≤ (n : ℝ) / (2 : ℝ)

theorem target_lemma : lemma_w16_shifted_harm_m1_upper_spec := by
  intro n
  have h : (∑ k ∈ Finset.Icc 1 n, (1:ℝ)/(((k+1):ℝ))) ≤ ∑ _ ∈ Finset.Icc 1 n, (1:ℝ)/2 := by
    apply Finset.sum_le_sum
    intro k hk
    have hl : (1:ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    apply one_div_le_one_div_of_le (by norm_num)
    push_cast
    linarith
  simpa [nsmul_eq_mul,div_eq_mul_inv] using h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

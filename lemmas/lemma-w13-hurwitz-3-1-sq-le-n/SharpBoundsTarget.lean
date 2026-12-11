import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Hurwitz Zeta ζ(2, 1/3) Partial Sum Trivial Upper n -/
noncomputable def lemma_w13_hurwitz_3_1_sq_le_n_spec : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (((3 * k - 2) : ℝ) ^ 2) ≤ (n : ℝ)

theorem target_lemma : lemma_w13_hurwitz_3_1_sq_le_n_spec := by
  intro n
  have h : (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (((3 * (k:ℝ) - 2) : ℝ) ^ 2)) ≤ ∑ _ ∈ Finset.Icc 1 n, (1:ℝ) := by
    apply Finset.sum_le_sum
    intro k hk
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hb : 1 ≤ 3 * (k:ℝ) - 2 := by linarith
    apply (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) (one_le_pow₀ hb)).trans
    norm_num
  simpa using h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Faulhaber 7th-Power Sums Trivial Upper n^8 -/
noncomputable def lemma_w13_faulhaber_k7_upper_spec : Prop :=
  ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 7 ≤ (n : ℝ) ^ 8

theorem target_lemma : lemma_w13_faulhaber_k7_upper_spec := by
  intro n
  calc
    _ ≤ ∑ _ ∈ Finset.Icc (1:ℕ) n, (n:ℝ)^7 := by
      apply Finset.sum_le_sum
      intro k hk
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (Finset.mem_Icc.mp hk).2) _
    _ = _ := by simp [pow_succ, mul_comm]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

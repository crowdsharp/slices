import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Coupon Collector Variance Ceiling Monotonicity in n. -/
noncomputable def lemma_w12_coupon_var_monotone_spec : Prop :=
  ∀ n : ℕ, ((n : ℝ) ^ 2) * ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ (((n + 1 : ℕ) : ℝ) ^ 2) * ∑ k ∈ Finset.Icc 1 (n + 1), (1 : ℝ) / ((k : ℝ) ^ 2)

theorem target_lemma : lemma_w12_coupon_var_monotone_spec := by
  intro n
  have hsub : Finset.Icc 1 n ⊆ Finset.Icc 1 (n+1) := by
    intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  have hs := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) hsub (fun k _ _ => by positivity)
  have hpow : (n : ℝ) ^ 2 ≤ (((n+1 : ℕ) : ℝ) ^ 2) := by
    gcongr
    exact_mod_cast Nat.le_succ n
  exact mul_le_mul hpow hs (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

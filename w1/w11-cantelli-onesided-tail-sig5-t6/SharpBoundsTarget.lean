import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 11 Constant Specification (`w11-cantelli-onesided-tail-sig5-t6` — Probability & Concentration · Cantelli Tail Bounds):
    Cantelli One-Sided Tail Probability Constant for Variance σ² = 25, Threshold t = 6.
    F. P. Cantelli's (1910) exact one-sided tail probability ceiling σ²/(σ²+t²) = 25/61 for mean-zero variance-≤25 random variables at t = 6, strictly beating two-sided Chebyshev σ²/t² = 25/36. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) = 0 →
    (∑ i : Fin n, w i * (x i) ^ 2) ≤ (25 : ℝ) →
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => (6 : ℝ) ≤ x i), w i) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (25/61 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro n w x hw hsum hmean hvar
  let A := Finset.univ.filter (fun i : Fin n => (6 : ℝ) ≤ x i)
  change (∑ i ∈ A, w i) ≤ _
  have pointwise (i : Fin n) (hi : i ∈ A) :
      (61/6 : ℝ)^2 * w i ≤ w i * (x i + (25/6 : ℝ))^2 := by
    have hi' : (6 : ℝ) ≤ x i := (Finset.mem_filter.mp hi).2
    have hb : (61/6 : ℝ) ≤ x i + (25/6 : ℝ) := by linarith only [hi']
    rw [mul_comm ((61/6 : ℝ)^2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hb 2) (hw i)
  have shifted :
      (∑ i, w i * (x i + (25/6 : ℝ))^2) =
        (∑ i, w i * (x i)^2) + (2*(25/6 : ℝ)) * (∑ i, w i*x i) + (25/6 : ℝ)^2 * (∑ i, w i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have tail_bound : (61/6 : ℝ)^2 * (∑ i ∈ A, w i) ≤ (1525/36 : ℝ) := by
    calc
      _ = ∑ i ∈ A, (61/6 : ℝ)^2 * w i := by rw [Finset.mul_sum]
      _ ≤ ∑ i ∈ A, w i * (x i + (25/6 : ℝ))^2 := Finset.sum_le_sum pointwise
      _ ≤ ∑ i, w i * (x i + (25/6 : ℝ))^2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A) (fun i _ _ => mul_nonneg (hw i) (sq_nonneg _))
      _ ≤ _ := by rw [shifted, hsum, hmean]; linarith only [hvar]
  nlinarith only [tail_bound]

theorem lower_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : (25/61 : ℝ) ≤ C := by
  let w : Fin 2 → ℝ := ![25/61, 36/61]
  let x : Fin 2 → ℝ := ![6, -(25/6 : ℝ)]
  have hh := h.2 2 w x (by intro i; fin_cases i <;> norm_num [w])
    (by norm_num [w, Fin.sum_univ_two]) (by norm_num [w, x, Fin.sum_univ_two])
    (by norm_num [w, x, Fin.sum_univ_two])
  norm_num [Finset.sum_filter, Fin.sum_univ_two, w, x] at hh
  exact hh

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-minimax-ridge-shrinkage-nsr-30-1` — Statistical Learning · Minimax Ridge Shrinkage):
    Distribution-Free Minimax Tikhonov–Ridge Linear Shrinkage MSE Risk at Noise-to-Signal Ratio 30/1.
    Exact distribution-free minimax linear-shrinkage MSE risk σ²/(1+σ²) = 30/(30+1) = 30/31 at noise-to-signal ratio σ² = 30/1 > 1, strictly outperforming both OLS (risk 30/1) and the zero estimator (risk 1). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∃ w : ℝ, ∀ (d n : ℕ) (θ : Fin d → ℝ) (prob : Fin n → ℝ) (ξ : Fin n → Fin d → ℝ),
    (∑ i : Fin d, (θ i) ^ 2) ≤ (1 : ℝ) →
    (∀ s : Fin n, 0 ≤ prob s) → (∑ s : Fin n, prob s) = 1 →
    (∀ i : Fin d, (∑ s : Fin n, prob s * ξ s i) = 0) →
    (∑ s : Fin n, prob s * (∑ i : Fin d, (ξ s i) ^ 2)) ≤ ((30 : ℝ) / (1 : ℝ)) →
    (∑ s : Fin n, prob s * (∑ i : Fin d, (w * (θ i + ξ s i) - θ i) ^ 2)) ≤ C

end SharpBounds

namespace SharpBounds
private theorem expected_squared_risk (d n : ℕ) (w : ℝ) (θ : Fin d → ℝ)
    (prob : Fin n → ℝ) (ξ : Fin n → Fin d → ℝ)
    (hmass : (∑ s, prob s) = 1)
    (hcenter : ∀ i, (∑ s, prob s * ξ s i) = 0) :
    (∑ s, prob s * (∑ i, (w * (θ i + ξ s i) - θ i)^2)) =
      (w-1)^2 * (∑ i, (θ i)^2) + w^2 * (∑ s, prob s * (∑ i, (ξ s i)^2)) := by
  have mixed : (∑ s, prob s * (∑ i, θ i * ξ s i)) = 0 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    calc
      _ = θ i * (∑ s, prob s * ξ s i) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro s _
        ring
      _ = 0 := by rw [hcenter, mul_zero]
  calc
    _ = ∑ s, (prob s * ((w-1)^2 * (∑ i, (θ i)^2)) +
          w^2 * (prob s * (∑ i, (ξ s i)^2)) +
          (2*w*(w-1)) * (prob s * (∑ i, θ i * ξ s i))) := by
      apply Finset.sum_congr rfl
      intro s _
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hmass, mixed,
        mul_zero, one_mul, add_zero]

theorem target_bound : target_pred (30/31 : ℝ) := by
  refine ⟨by norm_num, (1/31 : ℝ), ?_⟩
  intro d n θ prob ξ hsignal _ hmass hcenter hnoise
  rw [expected_squared_risk d n _ θ prob ξ hmass hcenter]
  nlinarith only [hsignal, hnoise]

theorem lower_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : (30/31 : ℝ) ≤ C := by
  obtain ⟨_, w, hw⟩ := h
  let θ : Fin 1 → ℝ := fun _ => 1
  let prob : Fin 2 → ℝ := ![1/2, 1/2]
  let ξ : Fin 2 → Fin 1 → ℝ := fun s _ =>
    (![Real.sqrt (30 : ℝ), -Real.sqrt (30 : ℝ)] : Fin 2 → ℝ) s
  have hsignal : (∑ i, (θ i)^2) = 1 := by norm_num [θ, Fin.sum_univ_one]
  have hnonneg : ∀ s, 0 ≤ prob s := by intro s; fin_cases s <;> norm_num [prob]
  have hmass : (∑ s, prob s) = 1 := by norm_num [prob, Fin.sum_univ_two]
  have hcenter : ∀ i, (∑ s, prob s * ξ s i) = 0 := by
    intro i
    norm_num [prob, ξ, Fin.sum_univ_two]
  have hsqrt : (Real.sqrt (30 : ℝ))^2 = (30 : ℝ) := Real.sq_sqrt (by norm_num)
  have hnoise : (∑ s, prob s * (∑ i, (ξ s i)^2)) = (30 : ℝ) := by
    simp only [prob, ξ, Fin.sum_univ_two, Fin.sum_univ_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, neg_sq, hsqrt]
    norm_num
  have hc := hw 1 2 θ prob ξ hsignal.le hnonneg hmass hcenter (by simpa only [div_one] using hnoise.le)
  rw [expected_squared_risk 1 2 w θ prob ξ hmass hcenter, hsignal, hnoise] at hc
  nlinarith only [hc, sq_nonneg (w - (1/31 : ℝ))]

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 9 Constant Specification (`w9-popoviciu-interval-var-10-to-15` — Probability & Concentration · Popoviciu Variance):
    Popoviciu Exact Variance Upper Constant on Interval [10, 15] (Width Δ = 5).
    Popoviciu's (1935) exact unconstrained-mean variance ceiling (b−a)²/4 = 25/4 for distributions on [10, 15], improving the uncentered diameter square Δ² = 25 by 4×. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i ∧ (10 : ℝ) ≤ x i ∧ x i ≤ (15 : ℝ)) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * (x i) ^ 2) - (∑ i : Fin n, w i * x i) ^ 2 ≤ C

end SharpBounds

namespace SharpBounds
private theorem centered_identity {n : ℕ} (w x : Fin n → ℝ)
    (hw : (∑ i, w i) = 1) (c : ℝ) :
    (∑ i, w i * (x i-c)^2) =
      (∑ i, w i*(x i)^2) - (∑ i, w i*x i)^2 + ((∑ i, w i*x i)-c)^2 := by
  calc
    _ = ∑ i, (w i*(x i)^2 - (2*c)*(w i*x i) + c^2*w i) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw, mul_one]
      ring

theorem target_bound : target_pred (25/4 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro n w x hr hw
  let m : ℝ := ((10 : ℝ)+15)/2
  have hp (i : Fin n) : w i*(x i-m)^2 ≤ (25/4 : ℝ)*w i := by
    obtain ⟨hi, hl, hu⟩ := hr i
    have hn := mul_nonneg hi (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu))
    dsimp [m]
    nlinarith only [hn]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hp i
  rw [← Finset.mul_sum, hw, mul_one, centered_identity w x hw m] at hs
  exact (le_add_of_nonneg_right (sq_nonneg ((∑ i, w i*x i)-m))).trans hs

theorem lower_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : (25/4 : ℝ) ≤ C := by
  let w : Fin 2 → ℝ := ![(1/2 : ℝ), 1/2]
  let x : Fin 2 → ℝ := ![10, 15]
  have hs := h.2 2 w x (by intro i; fin_cases i <;> norm_num [w,x])
    (by norm_num [w,Fin.sum_univ_two])
  norm_num [w,x,Fin.sum_univ_two] at hs
  exact hs
end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant

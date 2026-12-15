import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 11 Constant Specification (`w11-cantelli-onesided-tail-sig3-t26` — Probability & Concentration · Cantelli Tail Bounds):
    Cantelli One-Sided Tail Probability Constant for Variance σ² = 9, Threshold t = 26.
    F. P. Cantelli's (1910) exact one-sided tail probability ceiling σ²/(σ²+t²) = 9/685 for mean-zero variance-≤9 random variables at t = 26, strictly beating two-sided Chebyshev σ²/t² = 9/676. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (w x : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, w i) = 1 →
    (∑ i : Fin n, w i * x i) = 0 →
    (∑ i : Fin n, w i * (x i) ^ 2) ≤ (9 : ℝ) →
    (∑ i ∈ Finset.univ.filter (fun i : Fin n => (26 : ℝ) ≤ x i), w i) ≤ C

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (9/685 : ℝ) := by
  classical
  refine ⟨by norm_num, ?_⟩
  intro n w x hw hmass hmean hvar
  have hi (i : Fin n) :
      (if (26 : ℝ) ≤ x i then w i else 0) ≤
        (676/469225 : ℝ)*(w i*(x i+(9/26 : ℝ))^2) := by
    split_ifs with h
    · have hpos : 0 ≤ (x i - (26 : ℝ)) * (x i + (347/13 : ℝ)) :=
        mul_nonneg (sub_nonneg.mpr h) (by linarith only [h])
      have hscaled := mul_nonneg (hw i) hpos
      nlinarith only [hscaled]
    · exact mul_nonneg (by norm_num) (mul_nonneg (hw i) (sq_nonneg _))
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  have hshift : (∑ i, w i*(x i+(9/26 : ℝ))^2) = (∑ i, w i*(x i)^2) + (81/676 : ℝ) := by
    calc
      _ = ∑ i, (w i * (x i)^2 + (9/13 : ℝ)*(w i*x i) + (81/676 : ℝ)*w i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hmass, hmean, mul_zero, mul_one, add_zero]
  rw [Finset.sum_filter]
  simp only [← Finset.mul_sum, hshift] at hs
  linarith only [hs,hvar]

theorem lower_bound_for_any_valid_constant (C : ℝ) (hc : target_pred C) : (9/685 : ℝ) ≤ C := by
  let w : Fin 2 → ℝ := ![9/685, 676/685]
  let x : Fin 2 → ℝ := ![26, -(9/26 : ℝ)]
  have h := hc.2 2 w x (by intro i; fin_cases i <;> norm_num [w])
    (by norm_num [w,Fin.sum_univ_two])
    (by norm_num [w,x,Fin.sum_univ_two])
    (by norm_num [w,x,Fin.sum_univ_two])
  norm_num [Finset.sum_filter,w,x,Fin.sum_univ_two] at h
  exact h

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.lower_bound_for_any_valid_constant

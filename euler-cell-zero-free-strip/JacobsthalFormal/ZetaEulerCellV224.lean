import JacobsthalFormal.ZetaExplicitRightHalfPlaneV224
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-! Entire Euler-summation cells and a summable bound on every right half-plane
Re(s)>=delta>0. Multiplication by s-1 removes the apparent pole in each cell. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Set MeasureTheory intervalIntegral
open scoped BigOperators
noncomputable section

def zetaEulerCell (n : ℕ) (s : ℂ) : ℂ :=
  (s-1)*(n+1:ℂ)^(-s)+(n+2:ℂ)^(1-s)-(n+1:ℂ)^(1-s)

theorem zetaEulerCell_differentiable (n : ℕ) : Differentiable ℂ (zetaEulerCell n) := by
  have h1 : (n+1:ℂ) ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
  have h2 : (n+2:ℂ) ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
  exact ((differentiable_id.sub_const 1).mul
    (differentiable_id.neg.const_cpow (.inl h1))).add
    (((differentiable_const (1:ℂ)).sub differentiable_id).const_cpow (.inl h2)) |>.sub
    (((differentiable_const (1:ℂ)).sub differentiable_id).const_cpow (.inl h1))

theorem zetaEulerCell_one (n : ℕ) : zetaEulerCell n 1 = 0 := by
  simp [zetaEulerCell]

theorem zeta_real_cpow_hasDeriv {x : ℝ} (hx : 0 < x) (s : ℂ) :
    HasDerivAt (fun y : ℝ => (y:ℂ)^(-s)) (-s*(x:ℂ)^(-s-1)) x := by
  simpa using ((hasDerivAt_id (x:ℂ)).cpow_const
    (c := -s) (by simp [Complex.slitPlane, hx])).comp_ofReal

/-- A single power changes by at most its explicit derivative bound across a unit cell. -/
theorem zetaEuler_power_difference {s : ℂ} (hs : 0 < s.re) (n : ℕ)
    {x : ℝ} (hx : x ∈ Icc (n+1:ℝ) (n+2)) :
    ‖(n+1:ℂ)^(-s)-(x:ℂ)^(-s)‖ ≤ ‖s‖*(n+1:ℝ)^(-s.re-1) := by
  have hn : (0:ℝ) < n+1 := by positivity
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := fun y : ℝ => (y:ℂ)^(-s))
    (f' := fun y : ℝ => -s*(y:ℂ)^(-s-1))
    (a := (n+1:ℝ)) (b := n+2)
    (C := ‖s‖*(n+1:ℝ)^(-s.re-1))
    (fun y hy => (zeta_real_cpow_hasDeriv (lt_of_lt_of_le hn hy.1) s).hasDerivWithinAt)
    (by
      intro y hy
      simp only [norm_mul, norm_neg]
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (lt_of_lt_of_le hn hy.1)]
      simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hn hy.1 (by linarith)) (norm_nonneg s)) x hx
  have hlen : x-(n+1) ≤ 1 := by linarith [hx.2]
  have hC : 0 ≤ ‖s‖*(n+1:ℝ)^(-s.re-1) := by positivity
  have h' := h.trans (mul_le_mul_of_nonneg_left hlen hC)
  simpa only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
    mul_one, norm_sub_rev] using h'

/-- Exact cell formula; the s=1 case is handled separately, without dividing by zero. -/
theorem zetaEulerCell_integral (n : ℕ) (s : ℂ) :
    zetaEulerCell n s = (s-1)*
      ∫ x : ℝ in (n+1)..(n+2), ((n+1:ℂ)^(-s)-(x:ℂ)^(-s)) := by
  by_cases hs : s = 1
  · subst s
    simp [zetaEulerCell_one]
  have hn : (0:ℝ) ∉ uIcc (n+1:ℝ) (n+2) := by
    rw [uIcc_of_le (by linarith)]
    intro h
    have := h.1
    have hp : (0:ℝ) < n+1 := by positivity
    linarith
  have hi : IntervalIntegrable (fun x : ℝ => (x:ℂ)^(-s)) volume (n+1) (n+2) :=
    intervalIntegrable_cpow (.inr hn)
  rw [integral_sub intervalIntegrable_const hi, intervalIntegral.integral_const,
    integral_cpow (.inr ⟨by exact fun h => hs (neg_injective h), hn⟩)]
  simp only [show (n+2:ℝ)-(n+1) = 1 by ring, one_smul,
    Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_ofNat,
    Complex.ofReal_one, zetaEulerCell]
  have he : -s+1 = -(s-1) := by ring
  rw [he, show 1-s = -(s-1) by ring]
  have hne : s-1 ≠ 0 := sub_ne_zero.mpr hs
  field_simp [hne, sub_ne_zero.mpr (Ne.symm hs)]
  ring

/-- The bound is summable already for Re(s)>0, including to the left of 1. -/
theorem zetaEulerCell_norm_bound {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ‖zetaEulerCell n s‖ ≤ ‖s-1‖*‖s‖*(n+1:ℝ)^(-s.re-1) := by
  rw [zetaEulerCell_integral, norm_mul]
  have h := norm_integral_le_of_norm_le_const (a := (n+1:ℝ)) (b := n+2)
    (f := fun x : ℝ => (n+1:ℂ)^(-s)-(x:ℂ)^(-s))
    (C := ‖s‖*(n+1:ℝ)^(-s.re-1)) (by
      intro x hx
      rw [uIoc_of_le (show (n+1:ℝ) ≤ n+2 by linarith)] at hx
      exact zetaEuler_power_difference hs n (Ioc_subset_Icc_self hx))
  simp only [show (n+2:ℝ)-(n+1) = 1 by ring, abs_one, mul_one] at h
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg (s-1))).trans_eq (by ring)

theorem zetaEulerCell_summable {s : ℂ} (hs : 0 < s.re) :
    Summable (fun n => zetaEulerCell n s) := by
  have h : Summable (fun n : ℕ => (n+1:ℝ)^(-s.re-1)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -s.re-1 < -1))
  apply Summable.of_norm
  exact (h.mul_left (‖s-1‖*‖s‖)).of_nonneg_of_le (fun _ => norm_nonneg _)
    (zetaEulerCell_norm_bound hs)

end
end JacobsthalFormal

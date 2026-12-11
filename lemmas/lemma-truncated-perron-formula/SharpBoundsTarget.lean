import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/- Contour and kernel evaluation adapted from FormalPantheon RestrictedDigits, commit 5b7e1288f08bcfbd31470851660f51ed9d931462. -/

/-!
# The finite Perron kernel at the pole base

For the positive vertical line used in Perron's formula, this file evaluates
the one-term kernel at `y = 1`.  The normalization is obtained after
parametrizing `s = sigma + I * t`; see `MONTGOMERY-VAUGHAN-MNT-I`, Chapter 5,
Eq. (5.5), p. 137.
-/

open Complex MeasureTheory Set
open scoped Interval

namespace PrimesRestrictedDigits

/-- The finite vertical Perron kernel after parametrizing the line by `t`. -/
noncomputable def perronKernel (y sigma T : Real) : Complex :=
  ((1 / (2 * Real.pi) : Real) : Complex) *
    ∫ t in -T..T,
      (y : Complex) ^ ((sigma : Complex) + Complex.I * t) /
        ((sigma : Complex) + Complex.I * t)

private lemma inv_line_continuous (sigma : Real) (hsigma : 0 < sigma) :
    Continuous (fun t : Real =>
      (1 : Complex) / ((sigma : Complex) + Complex.I * t)) := by
  apply continuous_const.div₀
  · fun_prop
  · intro t ht
    have hre := congrArg Complex.re ht
    simp at hre
    exact hsigma.ne' hre

private lemma integral_inv_line_im_eq_zero (sigma T : Real) (hsigma : 0 < sigma) :
    (∫ t in -T..T,
      (1 : Complex) / ((sigma : Complex) + Complex.I * t)).im = 0 := by
  let f : Real -> Complex := fun t =>
    (1 : Complex) / ((sigma : Complex) + Complex.I * t)
  have hint : IntervalIntegrable f volume (-T) T :=
    (inv_line_continuous sigma hsigma).intervalIntegrable (-T) T
  have himap := intervalIntegral.intervalIntegral_im hint
  let g : Real -> Real := fun t => (f t).im
  have hodd (t : Real) : g (-t) = -g t := by
    simp [g, f, Complex.normSq_apply]
    ring
  have hcomp := intervalIntegral.integral_comp_neg (a := -T) (b := T) g
  have hsame : (∫ t in -T..T, g (-t)) = ∫ t in -T..T, g t := by
    simpa only [neg_neg] using hcomp
  have hneg : (∫ t in -T..T, g (-t)) = -(∫ t in -T..T, g t) := by
    simp_rw [hodd]
    exact intervalIntegral.integral_neg
  have hz : (∫ t in -T..T, g t) = 0 := by
    linarith
  calc
    (∫ t in -T..T,
      (1 : Complex) / ((sigma : Complex) + Complex.I * t)).im =
        (∫ t in -T..T, f t).im := by rfl
    _ = ∫ t in -T..T, (f t).im := himap.symm
    _ = ∫ t in -T..T, g t := by rfl
    _ = 0 := hz

/-- At `y = 1`, the finite kernel is the arctangent ratio. -/
theorem perronKernel_one_eq_arctan_ratio {sigma T : Real} (hsigma : 0 < sigma) :
    perronKernel 1 sigma T =
      ((Real.arctan (T / sigma) / Real.pi : Real) : Complex) := by
  let f : Real -> Complex := fun t =>
    (1 : Complex) / ((sigma : Complex) + Complex.I * t)
  have hint : IntervalIntegrable f volume (-T) T :=
    (inv_line_continuous sigma hsigma).intervalIntegrable (-T) T
  have hre : (∫ t in -T..T, f t).re = 2 * Real.arctan (T / sigma) := by
    have hpoint (t : Real) : (f t).re = sigma / (sigma ^ 2 + t ^ 2) := by
      simp [f, Complex.normSq_apply]
      congr 1; ring
    calc
      (∫ t in -T..T, f t).re = ∫ t in -T..T, (f t).re :=
        (intervalIntegral.intervalIntegral_re hint).symm
      _ = ∫ t in -T..T, sigma / (sigma ^ 2 + t ^ 2) := by
        apply intervalIntegral.integral_congr
        intro t ht
        simpa [pow_two] using hpoint t
      _ = 2 * Real.arctan (T / sigma) := by
        rw [integral_div_sq_add_sq]
        rw [show (-T) / sigma = -(T / sigma) by ring]
        rw [Real.arctan_neg]
        ring
  have him : (∫ t in -T..T, f t).im = 0 :=
    integral_inv_line_im_eq_zero sigma T hsigma
  have hint_eq : (∫ t in -T..T, f t) =
      ((2 * Real.arctan (T / sigma) : Real) : Complex) := by
    apply Complex.ext
    · simpa using hre
    · simpa using him
  rw [perronKernel]
  have hfun :
      (∫ t in -T..T,
        ((1 : Real) : Complex) ^ ((sigma : Complex) + Complex.I * t) /
          ((sigma : Complex) + Complex.I * t)) =
        ∫ t in -T..T, f t := by
    apply intervalIntegral.integral_congr
    intro t ht
    simp [f]
  rw [hfun]
  change ((1 / (2 * Real.pi) : Real) : Complex) * (∫ t in -T..T, f t) = _
  rw [hint_eq]
  push_cast
  field_simp [Real.pi_ne_zero]

private lemma arctan_le_self_of_nonneg {x : Real} (hx : 0 <= x) :
    Real.arctan x <= x := by
  have h :
      (∫ u in (0 : Real)..x, (1 + u ^ 2)⁻¹) <=
        ∫ _u in (0 : Real)..x, (1 : Real) :=
    intervalIntegral.integral_mono_on hx
      (intervalIntegral.intervalIntegrable_inv_one_add_sq (a := 0) (b := x))
      (intervalIntegrable_const (a := 0) (b := x) (c := (1 : Real)))
      (fun u _ => inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg u]))
  simpa using h

/-- The finite endpoint kernel has an explicit half-weight error. -/
theorem abs_arctan_ratio_sub_half_le
    {sigma T : Real} (hsigma : 0 < sigma) (hT : 0 < T) :
    abs (Real.arctan (T / sigma) / Real.pi - 1 / 2) <=
      sigma / (Real.pi * T) := by
  have hratio : 0 < T / sigma := div_pos hT hsigma
  have hinv : (T / sigma)⁻¹ = sigma / T := by
    field_simp
  have hnonpos : Real.arctan (T / sigma) / Real.pi - 1 / 2 <= 0 := by
    rw [sub_nonpos, div_le_iff₀ Real.pi_pos]
    nlinarith [Real.arctan_lt_pi_div_two (T / sigma)]
  rw [abs_of_nonpos hnonpos]
  have hidentity :
      -(Real.arctan (T / sigma) / Real.pi - 1 / 2) =
        Real.arctan (sigma / T) / Real.pi := by
    rw [<- hinv, Real.arctan_inv_of_pos hratio]
    field_simp [Real.pi_ne_zero]
    ring
  rw [hidentity]
  calc
    Real.arctan (sigma / T) / Real.pi <= (sigma / T) / Real.pi :=
      div_le_div_of_nonneg_right
        (arctan_le_self_of_nonneg (div_nonneg hsigma.le hT.le)) Real.pi_pos.le
    _ = sigma / (Real.pi * T) := by
      field_simp

/-- The one-term Perron kernel approaches its half weight quantitatively. -/
theorem norm_perronKernel_one_sub_half_le
    {sigma T : Real} (hsigma : 0 < sigma) (hT : 0 < T) :
    norm (perronKernel 1 sigma T - (1 / 2 : Complex)) <=
      sigma / (Real.pi * T) := by
  rw [perronKernel_one_eq_arctan_ratio hsigma]
  rw [show (1 / 2 : Complex) = ((1 / 2 : Real) : Complex) by norm_num]
  rw [<- Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact abs_arctan_ratio_sub_half_le hsigma hT

end PrimesRestrictedDigits

/-!
# Regularization of the pole in Perron's kernel

For a positive real base `y`, this module isolates the removable part of
`y ^ s / s`. This is the simple pole occurring in
`MONTGOMERY-VAUGHAN-MNT-I`, Chapter 5, Eq. (5.3), p. 137.
-/

open Complex Set

namespace PrimesRestrictedDigits

/-- The entire extension of `((y : Complex) ^ s - 1) / s` across `s = 0`. -/
noncomputable def perronRegularizedCpow (y : Real) (s : Complex) : Complex :=
  dslope (fun z : Complex => (y : Complex) ^ z) 0 s

/-- The removable part of the positive-base Perron kernel is entire. -/
theorem differentiable_perronRegularizedCpow {y : Real} (hy : 0 < y) :
    Differentiable Complex (perronRegularizedCpow y) := by
  rw [← differentiableOn_univ]
  exact (Complex.differentiableOn_dslope Filter.univ_mem).2 <|
    (differentiable_id.const_cpow
      (.inl <| Complex.ofReal_ne_zero.mpr hy.ne')).differentiableOn

/-- Away from zero, split the Perron kernel into its entire part and its
simple pole. -/
theorem perronCpow_div_eq_regularized_add_inv {y : Real} (_hy : 0 < y)
    {s : Complex} (hs : s ≠ 0) :
    (y : Complex) ^ s / s = perronRegularizedCpow y s + 1 / s := by
  rw [perronRegularizedCpow, dslope_of_ne _ hs]
  simp only [slope, sub_zero, cpow_zero, vsub_eq_sub, smul_eq_mul]
  field_simp
  ring

end PrimesRestrictedDigits

/-! # PerronRectangle -/

open Complex MeasureTheory Set
open scoped Interval

namespace PrimesRestrictedDigits

/-- Cauchy's exact boundary identity for the entire regularized numerator. -/
theorem perronRegularized_rectangle_identity {y sigma T : Real} (hy : 0 < y) :
    (∫ r in (0 : Real)..sigma,
          perronRegularizedCpow y (r + (-T) * Complex.I)) -
        (∫ r in (0 : Real)..sigma,
          perronRegularizedCpow y (r + T * Complex.I)) +
        Complex.I * (∫ t in (-T)..T,
          perronRegularizedCpow y (sigma + t * Complex.I)) -
        Complex.I * (∫ t in (-T)..T,
          perronRegularizedCpow y (0 + t * Complex.I)) = 0 := by
  simpa only [ofReal_zero, zero_add, smul_eq_mul, ofReal_neg, ofReal_mul,
    ofReal_ofNat] using
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (perronRegularizedCpow y) (Complex.mk 0 (-T)) (Complex.mk sigma T)
      (differentiable_perronRegularizedCpow hy).differentiableOn

end PrimesRestrictedDigits

/-!
# The symmetric Perron pole boundary

This module evaluates the simple-pole contribution on the symmetric rectangle
used in `MONTGOMERY-VAUGHAN-MNT-I`, Chapter 5, Eq. (5.9), pp. 139--140. Cauchy's
theorem is applied only to the entire regularized quotient; the four boundary
integrals of `1 / s` are evaluated separately.
-/

open Complex MeasureTheory Set
open scoped Interval

namespace PrimesRestrictedDigits

private noncomputable def perronQuotientIntegrand
    (y : Real) (s : Complex) : Complex :=
  (y : Complex) ^ s / s

private theorem inverse_vertical_pos_eq
    {sigma T : Real} (hsigma : 0 < sigma) :
    (∫ t in -T..T, (1 : Complex) /
      ((sigma : Complex) + Complex.I * t)) =
      ((2 * Real.arctan (T / sigma) : Real) : Complex) := by
  have h := perronKernel_one_eq_arctan_ratio (sigma := sigma) (T := T) hsigma
  rw [perronKernel] at h
  have hfun :
      (∫ t in -T..T,
        ((1 : Real) : Complex) ^ ((sigma : Complex) + Complex.I * t) /
          ((sigma : Complex) + Complex.I * t)) =
        ∫ t in -T..T, (1 : Complex) /
          ((sigma : Complex) + Complex.I * t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    simp
  rw [hfun] at h
  change ((1 / (2 * Real.pi) : Real) : Complex) *
      (∫ t in -T..T, (1 : Complex) /
        ((sigma : Complex) + Complex.I * t)) = _ at h
  apply mul_left_cancel₀ (show ((1 / (2 * Real.pi) : Real) : Complex) ≠ 0 by
    norm_num [Real.pi_ne_zero])
  rw [h]
  push_cast
  field_simp [Real.pi_ne_zero]

private theorem inverse_vertical_neg_eq
    {sigma T : Real} :
    (∫ t in -T..T, (1 : Complex) /
      ((-sigma : Complex) + Complex.I * t)) =
      -(∫ t in -T..T, (1 : Complex) /
        ((sigma : Complex) + Complex.I * t)) := by
  calc
    _ = ∫ t in -T..T, (1 : Complex) /
        ((-sigma : Complex) + Complex.I * (-t)) := by
      symm
      simpa only [neg_neg, Complex.ofReal_neg] using
        (intervalIntegral.integral_comp_neg
          (f := fun t : Real => (1 : Complex) /
            ((-sigma : Complex) + Complex.I * t))
          (a := -T) (b := T))
    _ = ∫ t in -T..T,
        -((1 : Complex) / ((sigma : Complex) + Complex.I * t)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      simp only []
      rw [show (-sigma : Complex) + Complex.I * (-(t : Complex)) =
          -((sigma : Complex) + Complex.I * (t : Complex)) by
        ring]
      rw [div_neg]
    _ = _ := intervalIntegral.integral_neg

private theorem inverse_horizontal_difference_eq
    {sigma T : Real} (_hsigma : 0 < sigma) (hT : 0 < T) :
    (∫ r in -sigma..sigma, (1 : Complex) /
        ((r : Complex) + (-T : Real) * Complex.I)) -
      (∫ r in -sigma..sigma, (1 : Complex) /
        ((r : Complex) + (T : Real) * Complex.I)) =
      ((4 * Real.arctan (sigma / T) : Real) : Complex) * Complex.I := by
  let bottom : Real → Complex := fun r =>
    (1 : Complex) / ((r : Complex) + (-T : Real) * Complex.I)
  let top : Real → Complex := fun r =>
    (1 : Complex) / ((r : Complex) + (T : Real) * Complex.I)
  have hbottom : Continuous bottom := by
    apply continuous_const.div₀
    · fun_prop
    · intro r hr
      have him := congrArg Complex.im hr
      simp at him
      linarith
  have htop : Continuous top := by
    apply continuous_const.div₀
    · fun_prop
    · intro r hr
      have him := congrArg Complex.im hr
      simp at him
      linarith
  have hpoint : bottom - top = fun r : Real =>
      (((2 * (T / (T ^ 2 + r ^ 2))) : Real) : Complex) * Complex.I := by
    funext r
    dsimp [bottom, top]
    have hden : T ^ 2 + r ^ 2 ≠ 0 := by positivity
    apply Complex.ext
    · simp only [Complex.sub_re, Complex.div_re, Complex.one_re,
        Complex.one_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, zero_mul, one_mul, sub_zero, add_zero, zero_add,
        Complex.normSq_apply]
      field_simp
      ring
    · simp only [Complex.sub_im, Complex.div_im, Complex.one_re,
        Complex.one_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, zero_mul, one_mul, sub_zero, add_zero, zero_add,
        Complex.normSq_apply]
      field_simp
      ring
  rw [← intervalIntegral.integral_sub
    (hbottom.intervalIntegrable (-sigma) sigma)
    (htop.intervalIntegrable (-sigma) sigma)]
  change (∫ r in -sigma..sigma, (bottom - top) r) = _
  rw [hpoint]
  rw [show (fun r : Real =>
      (((2 * (T / (T ^ 2 + r ^ 2))) : Real) : Complex) * Complex.I) =
      fun r : Real => ((2 : Real) : Complex) *
        ((T / (T ^ 2 + r ^ 2) : Real) : Complex) * Complex.I by
    funext r
    push_cast
    ring]
  rw [intervalIntegral.integral_mul_const]
  rw [intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_ofReal]
  rw [integral_div_sq_add_sq]
  rw [show -sigma / T = -(sigma / T) by ring, Real.arctan_neg]
  push_cast
  ring

/-- The boundary integral of `1 / s` on the symmetric rectangle is exactly
`2 * pi * I`. This is the separated residue calculation underlying
`MONTGOMERY-VAUGHAN-MNT-I`, Chapter 5, Eq. (5.9), pp. 139--140. -/
theorem inverse_symmetric_boundary_eq_two_pi_mul_I
    {sigma T : Real} (hsigma : 0 < sigma) (hT : 0 < T) :
    (∫ r in -sigma..sigma, (1 : Complex) /
          ((r : Complex) + (-T : Real) * Complex.I)) -
        (∫ r in -sigma..sigma, (1 : Complex) /
          ((r : Complex) + (T : Real) * Complex.I)) +
        Complex.I * (∫ t in -T..T, (1 : Complex) /
          ((sigma : Complex) + Complex.I * t)) -
        Complex.I * (∫ t in -T..T, (1 : Complex) /
          ((-sigma : Complex) + Complex.I * t)) =
      ((2 * Real.pi : Real) : Complex) * Complex.I := by
  rw [inverse_horizontal_difference_eq hsigma hT,
    inverse_vertical_pos_eq hsigma, inverse_vertical_neg_eq,
    inverse_vertical_pos_eq hsigma]
  have hratio : 0 < T / sigma := div_pos hT hsigma
  have hinv : (T / sigma)⁻¹ = sigma / T := by
    field_simp
  have hatan := Real.arctan_inv_of_pos hratio
  rw [hinv] at hatan
  apply Complex.ext <;> simp [hatan]; ring

/-- The boundary integral of `1 / s` is unchanged when the symmetric
rectangle is enlarged by different positive amounts on its two sides. -/
theorem inverse_asymmetric_boundary_eq_two_pi_mul_I
    {left right T : Real} (hleft : 0 < left) (hright : 0 < right)
    (hT : 0 < T) :
    (∫ r in -left..right, (1 : Complex) /
          ((r : Complex) + (-T : Real) * Complex.I)) -
        (∫ r in -left..right, (1 : Complex) /
          ((r : Complex) + (T : Real) * Complex.I)) +
        Complex.I * (∫ t in -T..T, (1 : Complex) /
          ((right : Complex) + Complex.I * t)) -
        Complex.I * (∫ t in -T..T, (1 : Complex) /
          ((-left : Complex) + Complex.I * t)) =
      ((2 * Real.pi : Real) : Complex) * Complex.I := by
  let d : Real := min left right / 2
  have hd : 0 < d := by
    dsimp [d]
    exact div_pos (lt_min hleft hright) (by norm_num)
  have hdleft : d < left := by
    have hmin := min_le_left left right
    dsimp [d]
    nlinarith
  have hdright : d < right := by
    have hmin := min_le_right left right
    dsimp [d]
    nlinarith
  have hLeftStrip :
      (∫ r in -left..-d, (1 : Complex) /
            ((r : Complex) + (-T : Real) * Complex.I)) -
          (∫ r in -left..-d, (1 : Complex) /
            ((r : Complex) + (T : Real) * Complex.I)) +
          Complex.I * (∫ t in -T..T, (1 : Complex) /
            ((-d : Complex) + Complex.I * t)) -
          Complex.I * (∫ t in -T..T, (1 : Complex) /
            ((-left : Complex) + Complex.I * t)) = 0 := by
    simpa only [Complex.ofReal_neg, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_ofNat, mul_comm] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn
        (fun s : Complex => (1 : Complex) / s)
        (Complex.mk (-left) (-T)) (Complex.mk (-d) T) (by
          intro s hs
          apply DifferentiableAt.differentiableWithinAt
          apply (differentiableAt_const (c := (1 : Complex))).div
            differentiableAt_id
          intro hsZero
          have hReZero := congrArg Complex.re hsZero
          rw [Complex.mem_reProdIm] at hs
          have hRe := hs.1
          rw [uIcc_of_le (by linarith : -left <= -d), Set.mem_Icc] at hRe
          simp at hReZero
          linarith)
  have hMiddle := inverse_symmetric_boundary_eq_two_pi_mul_I hd hT
  have hRightStrip :
      (∫ r in d..right, (1 : Complex) /
            ((r : Complex) + (-T : Real) * Complex.I)) -
          (∫ r in d..right, (1 : Complex) /
            ((r : Complex) + (T : Real) * Complex.I)) +
          Complex.I * (∫ t in -T..T, (1 : Complex) /
            ((right : Complex) + Complex.I * t)) -
          Complex.I * (∫ t in -T..T, (1 : Complex) /
            ((d : Complex) + Complex.I * t)) = 0 := by
    simpa only [Complex.ofReal_neg, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_ofNat, mul_comm] using
      Complex.integral_boundary_rect_eq_zero_of_differentiableOn
        (fun s : Complex => (1 : Complex) / s)
        (Complex.mk d (-T)) (Complex.mk right T) (by
          intro s hs
          apply DifferentiableAt.differentiableWithinAt
          apply (differentiableAt_const (c := (1 : Complex))).div
            differentiableAt_id
          intro hsZero
          have hReZero := congrArg Complex.re hsZero
          rw [Complex.mem_reProdIm] at hs
          have hRe := hs.1
          rw [uIcc_of_le hdright.le, Set.mem_Icc] at hRe
          simp at hReZero
          linarith)
  let bottom : Real -> Complex := fun r =>
    (1 : Complex) / ((r : Complex) + (-T : Real) * Complex.I)
  let top : Real -> Complex := fun r =>
    (1 : Complex) / ((r : Complex) + (T : Real) * Complex.I)
  have hBottomContinuous : Continuous bottom := by
    apply continuous_const.div₀
    · fun_prop
    · intro r hr
      have hIm := congrArg Complex.im hr
      simp at hIm
      linarith
  have hTopContinuous : Continuous top := by
    apply continuous_const.div₀
    · fun_prop
    · intro r hr
      have hIm := congrArg Complex.im hr
      simp at hIm
      linarith
  have hBottomSplit :
      (∫ r in -left..right, bottom r) =
        (∫ r in -left..-d, bottom r) +
          (∫ r in -d..d, bottom r) +
            ∫ r in d..right, bottom r := by
    calc
      _ = (∫ r in -left..d, bottom r) +
          ∫ r in d..right, bottom r :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hBottomContinuous.intervalIntegrable (-left) d)
          (hBottomContinuous.intervalIntegrable d right)).symm
      _ = _ := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hBottomContinuous.intervalIntegrable (-left) (-d))
          (hBottomContinuous.intervalIntegrable (-d) d)]
  have hTopSplit :
      (∫ r in -left..right, top r) =
        (∫ r in -left..-d, top r) +
          (∫ r in -d..d, top r) +
            ∫ r in d..right, top r := by
    calc
      _ = (∫ r in -left..d, top r) +
          ∫ r in d..right, top r :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hTopContinuous.intervalIntegrable (-left) d)
          (hTopContinuous.intervalIntegrable d right)).symm
      _ = _ := by
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hTopContinuous.intervalIntegrable (-left) (-d))
          (hTopContinuous.intervalIntegrable (-d) d)]
  change (∫ r in -left..right, bottom r) -
      (∫ r in -left..right, top r) + _ - _ = _
  rw [hBottomSplit, hTopSplit]
  linear_combination hLeftStrip + hMiddle + hRightStrip

/-- The counterclockwise boundary integral of `1 / (s - center)` is
`2 * pi * I` on every real-axis rectangle containing `center` in its
interior. -/
theorem inverse_sub_real_boundary_eq_two_pi_mul_I
    {a b center T : Real} (ha : a < center) (hb : center < b)
    (hT : 0 < T) :
    (∫ r in a..b, (1 : Complex) /
          (((r : Complex) + (-T : Real) * Complex.I) - center)) -
        (∫ r in a..b, (1 : Complex) /
          (((r : Complex) + (T : Real) * Complex.I) - center)) +
        Complex.I * (∫ t in -T..T, (1 : Complex) /
          (((b : Complex) + Complex.I * t) - center)) -
        Complex.I * (∫ t in -T..T, (1 : Complex) /
          (((a : Complex) + Complex.I * t) - center)) =
      ((2 * Real.pi : Real) : Complex) * Complex.I := by
  have h := inverse_asymmetric_boundary_eq_two_pi_mul_I
    (left := center - a) (right := b - center) (T := T)
    (sub_pos.mpr ha) (sub_pos.mpr hb) hT
  have hBottom :
      (∫ r in a..b, (1 : Complex) /
          (((r : Complex) + (-T : Real) * Complex.I) - center)) =
        ∫ r in a - center..b - center, (1 : Complex) /
          ((r : Complex) + (-T : Real) * Complex.I) := by
    simpa only [Complex.ofReal_add, Complex.ofReal_neg, sub_eq_add_neg,
      add_assoc, add_left_comm, add_comm] using
      (intervalIntegral.integral_comp_add_right
        (f := fun r : Real => (1 : Complex) /
          ((r : Complex) + (-T : Real) * Complex.I))
        (a := a) (b := b) (-center))
  have hTop :
      (∫ r in a..b, (1 : Complex) /
          (((r : Complex) + (T : Real) * Complex.I) - center)) =
        ∫ r in a - center..b - center, (1 : Complex) /
          ((r : Complex) + (T : Real) * Complex.I) := by
    simpa only [Complex.ofReal_add, Complex.ofReal_neg, sub_eq_add_neg,
      add_assoc, add_left_comm, add_comm] using
      (intervalIntegral.integral_comp_add_right
        (f := fun r : Real => (1 : Complex) /
          ((r : Complex) + (T : Real) * Complex.I))
        (a := a) (b := b) (-center))
  have hRight :
      (∫ t in -T..T, (1 : Complex) /
          (((b : Complex) + Complex.I * t) - center)) =
        ∫ t in -T..T, (1 : Complex) /
          (((b - center : Real) : Complex) + Complex.I * t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    change (1 : Complex) / (((b : Complex) + Complex.I * t) - center) =
      (1 : Complex) / (((b - center : Real) : Complex) + Complex.I * t)
    have hDenominator : (((b : Complex) + Complex.I * t) - center) =
        (((b - center : Real) : Complex) + Complex.I * t) := by
      push_cast
      ring
    rw [hDenominator]
  have hLeft :
      (∫ t in -T..T, (1 : Complex) /
          (((a : Complex) + Complex.I * t) - center)) =
        ∫ t in -T..T, (1 : Complex) /
          (((a - center : Real) : Complex) + Complex.I * t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    change (1 : Complex) / (((a : Complex) + Complex.I * t) - center) =
      (1 : Complex) / (((a - center : Real) : Complex) + Complex.I * t)
    have hDenominator : (((a : Complex) + Complex.I * t) - center) =
        (((a - center : Real) : Complex) + Complex.I * t) := by
      push_cast
      ring
    rw [hDenominator]
  have hLower : -(center - a) = a - center := by ring
  rw [hLower] at h
  have hCastLower :
      -((center - a : Real) : Complex) = ((a - center : Real) : Complex) := by
    push_cast
    ring
  rw [hCastLower] at h
  linear_combination h + hBottom - hTop +
    Complex.I * hRight - Complex.I * hLeft

end PrimesRestrictedDigits

/-!
# The symmetric Perron quotient boundary

This combines the entire positive-base Perron quotient with the separated
simple-pole boundary used in `MONTGOMERY-VAUGHAN-MNT-I`, Chapter 5,
Eq. (5.9), pp. 139--140.
-/

open Complex MeasureTheory Set
open scoped Interval

namespace PrimesRestrictedDigits

private noncomputable def perronSymmetricIntegrand
    (y : Real) (s : Complex) : Complex :=
  (y : Complex) ^ s / s

private theorem intervalIntegral_perronQuotient_split
    {y a b : Real} (hy : 0 < y) (path : Real → Complex)
    (hpath : Continuous path) (hne : ∀ t, path t ≠ 0) :
    (∫ t in a..b, perronSymmetricIntegrand y (path t)) =
      (∫ t in a..b, perronRegularizedCpow y (path t)) +
        ∫ t in a..b, (1 : Complex) / path t := by
  have hR : Continuous (fun t => perronRegularizedCpow y (path t)) :=
    (differentiable_perronRegularizedCpow hy).continuous.comp hpath
  have hInv : Continuous (fun t => (1 : Complex) / path t) := by
    exact continuous_const.div₀ hpath fun t ht => hne t ht
  rw [show (fun t => perronSymmetricIntegrand y (path t)) =
      fun t => perronRegularizedCpow y (path t) + (1 : Complex) / path t by
    funext t
    exact perronCpow_div_eq_regularized_add_inv hy (hne t)]
  exact intervalIntegral.integral_add
    (hR.intervalIntegrable a b) (hInv.intervalIntegrable a b)

/-- The entire part of Perron's quotient has zero boundary integral on the
symmetric rectangle. -/
theorem perronRegularized_symmetric_boundary_eq_zero
    {y sigma T : Real} (hy : 0 < y) :
    (∫ r in -sigma..sigma,
          perronRegularizedCpow y ((r : Complex) + (-T : Real) * Complex.I)) -
        (∫ r in -sigma..sigma,
          perronRegularizedCpow y ((r : Complex) + (T : Real) * Complex.I)) +
        Complex.I * (∫ t in -T..T,
          perronRegularizedCpow y ((sigma : Complex) + Complex.I * t)) -
        Complex.I * (∫ t in -T..T,
          perronRegularizedCpow y ((-sigma : Complex) + Complex.I * t)) = 0 := by
  simpa only [Complex.ofReal_neg, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_ofNat, mul_comm] using
    Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (perronRegularizedCpow y) (Complex.mk (-sigma) (-T)) (Complex.mk sigma T)
      (differentiable_perronRegularizedCpow hy).differentiableOn

private theorem perronQuotient_symmetric_boundary_eq_aux
    {y sigma T : Real} (hy : 0 < y) (hsigma : 0 < sigma) (hT : 0 < T) :
    (∫ r in -sigma..sigma,
          perronSymmetricIntegrand y
            ((r : Complex) + (-T : Real) * Complex.I)) -
        (∫ r in -sigma..sigma,
          perronSymmetricIntegrand y
            ((r : Complex) + (T : Real) * Complex.I)) +
        Complex.I * (∫ t in -T..T,
          perronSymmetricIntegrand y
            ((sigma : Complex) + Complex.I * t)) -
        Complex.I * (∫ t in -T..T,
          perronSymmetricIntegrand y
            ((-sigma : Complex) + Complex.I * t)) =
      ((2 * Real.pi : Real) : Complex) * Complex.I := by
  have hbottom := intervalIntegral_perronQuotient_split
    (a := -sigma) (b := sigma) hy
    (fun r : Real => (r : Complex) + (-T : Real) * Complex.I) (by fun_prop) (by
      intro r hr
      have him := congrArg Complex.im hr
      simp at him
      linarith)
  have htop := intervalIntegral_perronQuotient_split
    (a := -sigma) (b := sigma) hy
    (fun r : Real => (r : Complex) + (T : Real) * Complex.I) (by fun_prop) (by
      intro r hr
      have him := congrArg Complex.im hr
      simp at him
      linarith)
  have hright := intervalIntegral_perronQuotient_split
    (a := -T) (b := T) hy
    (fun t : Real => (sigma : Complex) + Complex.I * t) (by fun_prop) (by
      intro t ht
      have hre := congrArg Complex.re ht
      simp at hre
      linarith)
  have hleft := intervalIntegral_perronQuotient_split
    (a := -T) (b := T) hy
    (fun t : Real => (-sigma : Complex) + Complex.I * t) (by fun_prop) (by
      intro t ht
      have hre := congrArg Complex.re ht
      simp at hre
      linarith)
  have hreg := perronRegularized_symmetric_boundary_eq_zero
    (y := y) (sigma := sigma) (T := T) hy
  have hinv := inverse_symmetric_boundary_eq_two_pi_mul_I hsigma hT
  rw [hbottom, htop, hright, hleft]
  linear_combination hreg + hinv

/-- The original quotient has residue-one boundary on the symmetric rectangle.
Every boundary point is nonzero, and the pole is handled only through the
separated identities above. See `MONTGOMERY-VAUGHAN-MNT-I`, Chapter 5,
Eq. (5.9), pp. 139--140. -/
theorem perronQuotient_symmetric_boundary_eq
    {y sigma T : Real} (hy : 0 < y) (hsigma : 0 < sigma) (hT : 0 < T) :
    (∫ r in -sigma..sigma,
          (y : Complex) ^ ((r : Complex) + (-T : Real) * Complex.I) /
            ((r : Complex) + (-T : Real) * Complex.I)) -
        (∫ r in -sigma..sigma,
          (y : Complex) ^ ((r : Complex) + (T : Real) * Complex.I) /
            ((r : Complex) + (T : Real) * Complex.I)) +
        Complex.I * (∫ t in -T..T,
          (y : Complex) ^ ((sigma : Complex) + Complex.I * t) /
            ((sigma : Complex) + Complex.I * t)) -
        Complex.I * (∫ t in -T..T,
          (y : Complex) ^ ((-sigma : Complex) + Complex.I * t) /
            ((-sigma : Complex) + Complex.I * t)) =
      ((2 * Real.pi : Real) : Complex) * Complex.I := by
  simpa only [perronSymmetricIntegrand] using
    perronQuotient_symmetric_boundary_eq_aux hy hsigma hT

end PrimesRestrictedDigits

/-!
# The low-base branch of the finite Perron kernel

For `0 < y <= 1 / 2`, shifting the original quotient to the right retains the
factor `y ^ sigma`.  This is the low-base case of
`MONTGOMERY-VAUGHAN-MNT-I`, Chapter 5, Eq. (5.9), pp. 139--140.
-/

open Complex MeasureTheory Set Filter
open scoped Interval

namespace PrimesRestrictedDigits

private noncomputable def lowBaseIntegrand (y : Real) (s : Complex) : Complex :=
  (y : Complex) ^ s / s

private lemma differentiableOn_lowBaseIntegrand_rect
    {y sigma R T : Real} (hy : 0 < y) (hsigma : 0 < sigma)
    (hsigmaR : sigma <= R) :
    DifferentiableOn Complex (lowBaseIntegrand y)
      ([[sigma, R]] ×ℂ [[-T, T]]) := by
  apply DifferentiableOn.fun_div
  · exact (differentiable_id.const_cpow
      (.inl <| Complex.ofReal_ne_zero.mpr hy.ne')).differentiableOn
  · exact differentiableOn_id
  · intro z hz
    rw [Complex.mem_reProdIm] at hz
    have hzre : sigma <= z.re := by
      rw [uIcc_of_le hsigmaR] at hz
      exact hz.1.1
    intro hzero
    have : z.re = 0 := congrArg Complex.re hzero
    linarith

private lemma norm_lowBaseIntegrand_horizontal_le
    {y sigma R T : Real} (hy : 0 < y) (hyone : y < 1)
    (hsigmaR : sigma <= R) (hT : 0 < T) (epsilon : Real)
    (hepsilon : epsilon = 1 ∨ epsilon = -1) :
    ‖∫ u in sigma..R,
      lowBaseIntegrand y ((u : Complex) + (epsilon * T : Real) * Complex.I)‖ <=
      y ^ sigma / (T * (-Real.log y)) := by
  have hlog : Real.log y < 0 := Real.log_neg hy hyone
  let g : Real -> Real := fun u => y ^ u / T
  have hgcont : Continuous g := by
    dsimp [g]
    exact (Real.continuous_const_rpow hy.ne').div_const T
  have hpoint (u : Real) :
      ‖lowBaseIntegrand y ((u : Complex) + (epsilon * T : Real) * Complex.I)‖ <=
        g u := by
    rw [lowBaseIntegrand, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      sub_zero, add_zero]
    have hden : T <= ‖(u : Complex) + (epsilon * T : Real) * Complex.I‖ := by
      have him := Complex.abs_im_le_norm
        ((u : Complex) + (epsilon * T : Real) * Complex.I)
      rcases hepsilon with rfl | rfl <;> simpa [abs_of_pos hT] using him
    have hnum : 0 <= y ^ u := Real.rpow_nonneg hy.le u
    exact div_le_div_of_nonneg_left hnum hT hden
  calc
    ‖∫ u in sigma..R,
        lowBaseIntegrand y ((u : Complex) + (epsilon * T : Real) * Complex.I)‖ <=
        ∫ u in sigma..R, g u :=
      intervalIntegral.norm_integral_le_of_norm_le hsigmaR
        (Eventually.of_forall fun u _hu => hpoint u)
        (hgcont.intervalIntegrable sigma R)
    _ <= ∫ u in Ioi sigma, g u := by
      rw [intervalIntegral.integral_of_le hsigmaR]
      apply MeasureTheory.setIntegral_mono_set
      · have hexp := integrableOn_exp_mul_Ioi hlog sigma
        have heq : g = fun u => Real.exp (Real.log y * u) / T := by
          funext u
          simp only [g, Real.rpow_def_of_pos hy]
        rw [heq]
        exact hexp.div_const T
      · exact Eventually.of_forall fun u =>
          div_nonneg (Real.rpow_nonneg hy.le u) hT.le
      · exact Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self
    _ = y ^ sigma / (T * (-Real.log y)) := by
      have hexp : (∫ u in Ioi sigma, g u) =
          (∫ u in Ioi sigma, Real.exp (Real.log y * u)) / T := by
        rw [MeasureTheory.integral_div]
        congr 1
        apply MeasureTheory.integral_congr_ae
        filter_upwards with u
        rw [Real.rpow_def_of_pos hy]
      rw [hexp, integral_exp_mul_Ioi hlog]
      rw [Real.rpow_def_of_pos hy]
      field_simp


private lemma norm_lowBaseIntegrand_vertical_le
    {y sigma R T : Real} (hy : 0 < y) (hsigma : 0 < sigma)
    (hsigmaR : sigma <= R) (hT : 0 < T) :
    ‖∫ t in -T..T,
      lowBaseIntegrand y ((R : Complex) + Complex.I * t)‖ <=
      (y ^ R / sigma) * (2 * T) := by
  calc
    ‖∫ t in -T..T,
        lowBaseIntegrand y ((R : Complex) + Complex.I * t)‖ <=
        (y ^ R / sigma) * abs (T - -T) :=
      intervalIntegral.norm_integral_le_of_norm_le_const (C := y ^ R / sigma) (by
        intro t ht
        rw [lowBaseIntegrand, norm_div,
          Complex.norm_cpow_eq_rpow_re_of_pos hy]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
          sub_zero, add_zero]
        have hR : sigma <= ‖(R : Complex) + Complex.I * t‖ := by
          calc
            sigma <= R := hsigmaR
            _ = abs (((R : Complex) + Complex.I * t).re) := by
              rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re]
              simp [abs_of_nonneg (hsigma.le.trans hsigmaR)]
            _ <= ‖(R : Complex) + Complex.I * t‖ := Complex.abs_re_le_norm _
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le R) hsigma hR)
    _ = (y ^ R / sigma) * (2 * T) := by
      rw [abs_of_pos (by linarith : 0 < T - -T)]
      ring

private lemma norm_lowBaseVerticalIntegral_le
    {y sigma T : Real} (hy : 0 < y) (hyone : y < 1)
    (hsigma : 0 < sigma) (hT : 0 < T) :
    ‖∫ t in -T..T,
      lowBaseIntegrand y ((sigma : Complex) + Complex.I * t)‖ <=
      2 * (y ^ sigma / (T * (-Real.log y))) := by
  let H : Real := y ^ sigma / (T * (-Real.log y))
  have hfinite (R : Real) (hsigmaR : sigma <= R) :
      ‖∫ t in -T..T,
        lowBaseIntegrand y ((sigma : Complex) + Complex.I * t)‖ <=
        2 * H + (y ^ R / sigma) * (2 * T) := by
    let B : Complex := ∫ u in sigma..R,
      lowBaseIntegrand y ((u : Complex) + (-T : Real) * Complex.I)
    let U : Complex := ∫ u in sigma..R,
      lowBaseIntegrand y ((u : Complex) + (T : Real) * Complex.I)
    let V : Complex := ∫ t in -T..T,
      lowBaseIntegrand y ((R : Complex) + Complex.I * t)
    let W : Complex := ∫ t in -T..T,
      lowBaseIntegrand y ((sigma : Complex) + Complex.I * t)
    have hcont := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (lowBaseIntegrand y) (Complex.mk sigma (-T)) (Complex.mk R T)
      (differentiableOn_lowBaseIntegrand_rect hy hsigma hsigmaR)
    have hboundary : B - U + Complex.I * V - Complex.I * W = 0 := by
      simpa [B, U, V, W, smul_eq_mul, mul_comm] using hcont
    have hsolve : Complex.I * W = B - U + Complex.I * V := by
      linear_combination -hboundary
    have hnorm : ‖W‖ <= ‖B‖ + ‖U‖ + ‖V‖ := by
      calc
        ‖W‖ = ‖Complex.I * W‖ := by simp
        _ = ‖B - U + Complex.I * V‖ := by rw [hsolve]
        _ <= ‖B - U‖ + ‖Complex.I * V‖ := norm_add_le _ _
        _ <= (‖B‖ + ‖U‖) + ‖V‖ := by
          gcongr
          · exact norm_sub_le B U
          · simp
    have hB : ‖B‖ <= H := by
      change ‖∫ u in sigma..R,
        lowBaseIntegrand y ((u : Complex) + (-T : Real) * Complex.I)‖ <=
          y ^ sigma / (T * (-Real.log y))
      simpa only [neg_one_mul] using
        (norm_lowBaseIntegrand_horizontal_le (y := y) (sigma := sigma) (R := R)
          (T := T) hy hyone hsigmaR hT (-1) (Or.inr rfl))
    have hU : ‖U‖ <= H := by
      change ‖∫ u in sigma..R,
        lowBaseIntegrand y ((u : Complex) + (T : Real) * Complex.I)‖ <=
          y ^ sigma / (T * (-Real.log y))
      simpa only [one_mul] using
        (norm_lowBaseIntegrand_horizontal_le (y := y) (sigma := sigma) (R := R)
          (T := T) hy hyone hsigmaR hT 1 (Or.inl rfl))
    have hV : ‖V‖ <= (y ^ R / sigma) * (2 * T) := by
      change ‖∫ t in -T..T,
        lowBaseIntegrand y ((R : Complex) + Complex.I * t)‖ <=
          (y ^ R / sigma) * (2 * T)
      exact norm_lowBaseIntegrand_vertical_le (y := y) (sigma := sigma)
        (R := R) (T := T) hy hsigma hsigmaR hT
    change ‖∫ t in -T..T,
      lowBaseIntegrand y ((sigma : Complex) + Complex.I * t)‖ <=
        2 * H + (y ^ R / sigma) * (2 * T)
    linarith
  have hlim : Tendsto (fun R : Real => 2 * H + (y ^ R / sigma) * (2 * T))
      atTop (nhds (2 * H)) := by
    have hyrpow : Tendsto (fun R : Real => y ^ R) atTop (nhds 0) :=
      tendsto_rpow_atTop_of_base_lt_one y (by linarith) hyone
    convert tendsto_const_nhds.add ((hyrpow.div_const sigma).mul_const (2 * T)) using 1;
      simp
  exact ge_of_tendsto hlim <|
    (eventually_ge_atTop sigma).mono fun R hR => hfinite R hR

/-- The low-base Perron branch retains the sharp factor `y ^ sigma`; see
`MONTGOMERY-VAUGHAN-MNT-I`, Chapter 5, Eq. (5.9), pp. 139--140. -/
theorem norm_perronKernel_lowBase_le
    {y sigma T : Real} (hy : 0 < y) (hyone : y < 1)
    (hsigma : 0 < sigma) (hT : 0 < T) :
    ‖perronKernel y sigma T‖ <=
      y ^ sigma / (Real.pi * T * (-Real.log y)) := by
  have hraw := norm_lowBaseVerticalIntegral_le hy hyone hsigma hT
  rw [perronKernel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
  calc
    (1 / (2 * Real.pi)) *
        ‖∫ t in -T..T,
          (y : Complex) ^ ((sigma : Complex) + Complex.I * t) /
            ((sigma : Complex) + Complex.I * t)‖ <=
        (1 / (2 * Real.pi)) *
          (2 * (y ^ sigma / (T * (-Real.log y)))) := by
      gcongr
      simpa [lowBaseIntegrand] using hraw
    _ = y ^ sigma / (Real.pi * T * (-Real.log y)) := by
      field_simp [Real.pi_ne_zero]

end PrimesRestrictedDigits

/-!
# The high-base branch of the finite Perron kernel

For `y >= 2`, the symmetric residue identity and the sharp low-base branch at
`y⁻¹` retain the factor `y ^ sigma`. This proves the first case of
`MONTGOMERY-VAUGHAN-MNT-I`, Chapter 5, Eq. (5.9), pp. 139--140.
-/

open Complex MeasureTheory Set Filter
open scoped Interval

namespace PrimesRestrictedDigits

private noncomputable def highBaseIntegrand (y : Real) (s : Complex) : Complex :=
  (y : Complex) ^ s / s

private theorem perronKernel_neg_line_eq_neg_inv
    {y sigma T : Real} (hy : 0 < y) :
    perronKernel y (-sigma) T = -perronKernel y⁻¹ sigma T := by
  rw [perronKernel, perronKernel]
  simp only [Complex.ofReal_neg, Complex.ofReal_inv]
  have hraw : (∫ t in -T..T,
      (y : Complex) ^ ((-sigma : Complex) + Complex.I * t) /
        ((-sigma : Complex) + Complex.I * t)) =
      -(∫ t in -T..T,
        (y⁻¹ : Complex) ^ ((sigma : Complex) + Complex.I * t) /
          ((sigma : Complex) + Complex.I * t)) := by
    calc
      _ = ∫ t in -T..T,
          (y : Complex) ^ ((-sigma : Complex) + Complex.I * (-t)) /
            ((-sigma : Complex) + Complex.I * (-t)) := by
        symm
        simpa only [neg_neg, Complex.ofReal_neg] using
          (intervalIntegral.integral_comp_neg
            (f := fun t : Real =>
              (y : Complex) ^ ((-sigma : Complex) + Complex.I * t) /
                ((-sigma : Complex) + Complex.I * t))
            (a := -T) (b := T))
      _ = ∫ t in -T..T,
          -((y⁻¹ : Complex) ^ ((sigma : Complex) + Complex.I * t) /
            ((sigma : Complex) + Complex.I * t)) := by
        apply intervalIntegral.integral_congr
        intro t ht
        simp only []
        have hexp : (-sigma : Complex) + Complex.I * (-(t : Complex)) =
            -((sigma : Complex) + Complex.I * (t : Complex)) := by
          ring
        rw [hexp, Complex.cpow_neg]
        rw [Complex.inv_cpow]
        · rw [div_neg]
        · rw [Complex.arg_ofReal_of_nonneg hy.le]
          exact Real.pi_ne_zero.symm
      _ = _ := intervalIntegral.integral_neg
  rw [hraw]
  ring

private lemma norm_highBase_horizontal_le
    {y sigma T : Real} (hy : 0 < y) (hyone : 1 < y)
    (hsigma : 0 < sigma) (hT : 0 < T) (epsilon : Real)
    (hepsilon : epsilon = 1 ∨ epsilon = -1) :
    ‖∫ r in -sigma..sigma,
      highBaseIntegrand y ((r : Complex) + (epsilon * T : Real) * Complex.I)‖ ≤
      (y ^ sigma - y ^ (-sigma)) / (T * Real.log y) := by
  have hlog : 0 < Real.log y := Real.log_pos hyone
  let g : Real → Real := fun r => y ^ r / T
  have hgcont : Continuous g := by
    dsimp [g]
    exact (Real.continuous_const_rpow hy.ne').div_const T
  have hpoint (r : Real) :
      ‖highBaseIntegrand y ((r : Complex) + (epsilon * T : Real) * Complex.I)‖ ≤
        g r := by
    rw [highBaseIntegrand, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hy]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul,
      sub_zero, add_zero]
    have hden : T ≤ ‖(r : Complex) + (epsilon * T : Real) * Complex.I‖ := by
      have him := Complex.abs_im_le_norm
        ((r : Complex) + (epsilon * T : Real) * Complex.I)
      rcases hepsilon with rfl | rfl <;> simpa [abs_of_pos hT] using him
    exact div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le r) hT hden
  have hderiv (r : Real) :
      HasDerivAt (fun u : Real => y ^ u / (T * Real.log y)) (g r) r := by
    dsimp [g]
    have hcoeff : Real.log y * 1 * y ^ r / (T * Real.log y) = y ^ r / T := by
      field_simp [hT.ne', hlog.ne']
    simpa only [id_eq, hcoeff] using
      (((hasDerivAt_id (x := r)).const_rpow hy).div_const
        (T * Real.log y))
  have hgint : IntervalIntegrable g volume (-sigma) sigma :=
    hgcont.intervalIntegrable (-sigma) sigma
  calc
    ‖∫ r in -sigma..sigma,
        highBaseIntegrand y ((r : Complex) + (epsilon * T : Real) * Complex.I)‖ ≤
        ∫ r in -sigma..sigma, g r :=
      intervalIntegral.norm_integral_le_of_norm_le (by linarith)
        (Eventually.of_forall fun r hr => hpoint r) hgint
    _ = y ^ sigma / (T * Real.log y) -
        y ^ (-sigma) / (T * Real.log y) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r hr => hderiv r) hgint
    _ = (y ^ sigma - y ^ (-sigma)) / (T * Real.log y) := by ring

/-- The high-base Perron branch differs from its residue one by the sharp
factor `y ^ sigma`; see `MONTGOMERY-VAUGHAN-MNT-I`, Chapter 5, Eq. (5.9),
pp. 139--140. -/
theorem norm_perronKernel_sub_one_highBase_le
    {y sigma T : Real} (hyone : 1 < y) (hsigma : 0 < sigma) (hT : 0 < T) :
    ‖perronKernel y sigma T - 1‖ ≤
      y ^ sigma / (Real.pi * T * Real.log y) := by
  have hy : 0 < y := zero_lt_one.trans hyone
  have hlog : 0 < Real.log y := Real.log_pos hyone
  let bottom : Complex := ∫ r in -sigma..sigma,
    highBaseIntegrand y ((r : Complex) + (-T : Real) * Complex.I)
  let top : Complex := ∫ r in -sigma..sigma,
    highBaseIntegrand y ((r : Complex) + (T : Real) * Complex.I)
  let right : Complex := ∫ t in -T..T,
    highBaseIntegrand y ((sigma : Complex) + Complex.I * t)
  let left : Complex := ∫ t in -T..T,
    highBaseIntegrand y ((-sigma : Complex) + Complex.I * t)
  let factor : Complex := ((1 / (2 * Real.pi) : Real) : Complex)
  have hboundary : bottom - top + Complex.I * right - Complex.I * left =
      ((2 * Real.pi : Real) : Complex) * Complex.I := by
    dsimp [bottom, top, right, left, highBaseIntegrand]
    exact perronQuotient_symmetric_boundary_eq hy hsigma hT
  have hvertical : right - left =
      ((2 * Real.pi : Real) : Complex) + Complex.I * (bottom - top) := by
    have hI : Complex.I * (right - left) =
        ((2 * Real.pi : Real) : Complex) * Complex.I - (bottom - top) := by
      linear_combination hboundary
    calc
      right - left = (-Complex.I) * (Complex.I * (right - left)) := by
        simp only [← mul_assoc, neg_mul, Complex.I_mul_I,
          one_mul, neg_neg]
      _ = (-Complex.I) *
          (((2 * Real.pi : Real) : Complex) * Complex.I - (bottom - top)) := by
        rw [hI]
      _ = ((2 * Real.pi : Real) : Complex) +
          Complex.I * (bottom - top) := by
        rw [mul_sub]
        have hc : (-Complex.I) *
            (((2 * Real.pi : Real) : Complex) * Complex.I) =
            ((2 * Real.pi : Real) : Complex) := by
          calc
            (-Complex.I) * (((2 * Real.pi : Real) : Complex) * Complex.I) =
                ((2 * Real.pi : Real) : Complex) *
                  ((-Complex.I) * Complex.I) := by ring
            _ = ((2 * Real.pi : Real) : Complex) := by simp
        rw [hc]
        ring
  have hkernel : perronKernel y sigma T - 1 =
      perronKernel y (-sigma) T + factor * Complex.I * (bottom - top) := by
    rw [perronKernel, perronKernel]
    dsimp [right, left, factor, highBaseIntegrand]
    simp only [Complex.ofReal_neg]
    change factor * right - 1 = factor * left + factor * Complex.I * (bottom - top)
    rw [show right = left + ((2 * Real.pi : Real) : Complex) +
        Complex.I * (bottom - top) by linear_combination hvertical]
    dsimp [factor]
    push_cast
    field_simp [Real.pi_ne_zero]
    ring
  have hyinvpos : 0 < y⁻¹ := inv_pos.mpr hy
  have hyinvlt : y⁻¹ < 1 := inv_lt_one_of_one_lt₀ hyone
  have hlow0 := norm_perronKernel_lowBase_le hyinvpos hyinvlt hsigma hT
  have hlow : ‖perronKernel y⁻¹ sigma T‖ ≤
      y ^ (-sigma) / (Real.pi * T * Real.log y) := by
    rw [Real.log_inv, neg_neg] at hlow0
    rw [Real.rpow_neg_eq_inv_rpow]
    exact hlow0
  have hleft : ‖perronKernel y (-sigma) T‖ ≤
      y ^ (-sigma) / (Real.pi * T * Real.log y) := by
    rw [perronKernel_neg_line_eq_neg_inv hy, norm_neg]
    exact hlow
  have hbottom : ‖bottom‖ ≤
      (y ^ sigma - y ^ (-sigma)) / (T * Real.log y) := by
    dsimp [bottom]
    simpa only [neg_one_mul] using
      (norm_highBase_horizontal_le (y := y) (sigma := sigma) (T := T)
        hy hyone hsigma hT (-1) (Or.inr rfl))
  have htop : ‖top‖ ≤
      (y ^ sigma - y ^ (-sigma)) / (T * Real.log y) := by
    dsimp [top]
    simpa only [one_mul] using
      (norm_highBase_horizontal_le (y := y) (sigma := sigma) (T := T)
        hy hyone hsigma hT 1 (Or.inl rfl))
  have hfactor : ‖factor‖ = 1 / (2 * Real.pi) := by
    dsimp [factor]
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos]
    positivity
  have hhorizontal : ‖factor * Complex.I * (bottom - top)‖ ≤
      (y ^ sigma - y ^ (-sigma)) /
        (Real.pi * T * Real.log y) := by
    rw [norm_mul, norm_mul, hfactor, norm_I]
    calc
      1 / (2 * Real.pi) * 1 * ‖bottom - top‖ =
          1 / (2 * Real.pi) * ‖bottom - top‖ := by ring
      _ ≤ 1 / (2 * Real.pi) * (‖bottom‖ + ‖top‖) := by
        gcongr
        exact norm_sub_le bottom top
      _ ≤ 1 / (2 * Real.pi) *
          (2 * ((y ^ sigma - y ^ (-sigma)) / (T * Real.log y))) := by
        gcongr
        linarith
      _ = (y ^ sigma - y ^ (-sigma)) /
          (Real.pi * T * Real.log y) := by
        field_simp [Real.pi_ne_zero, hT.ne', hlog.ne']
  rw [hkernel]
  calc
    ‖perronKernel y (-sigma) T + factor * Complex.I * (bottom - top)‖ ≤
        ‖perronKernel y (-sigma) T‖ +
          ‖factor * Complex.I * (bottom - top)‖ := norm_add_le _ _
    _ ≤ y ^ (-sigma) / (Real.pi * T * Real.log y) +
        (y ^ sigma - y ^ (-sigma)) /
          (Real.pi * T * Real.log y) := add_le_add hleft hhorizontal
    _ = y ^ sigma / (Real.pi * T * Real.log y) := by ring

end PrimesRestrictedDigits

open Complex MeasureTheory Set
open scoped Interval

namespace PrimesRestrictedDigits

private theorem logKernel_near
    {a c T : ℝ} (hc : 0 < c) (hT : 0 < T) (ha : T * |a| ≤ 1) :
    ∃ r : ℝ,
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        (∫ t in -T..T, Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) /
          ((c : ℂ) + Complex.I * t)) = (r : ℂ) ∧
      |r| ≤ 1 ∧ (0 ≤ a → 0 ≤ r) := by
  let f (t : ℝ) : ℂ :=
    Complex.exp (((a * t : ℝ) : ℂ) * Complex.I) / ((c : ℂ) + Complex.I * t)
  let g (t : ℝ) := (f t).re
  let p (t : ℝ) := c / (c ^ 2 + t ^ 2)
  have hp (t : ℝ) : 0 < c ^ 2 + t ^ 2 := by positivity
  have hcpx : Continuous f := by
    unfold f
    apply Continuous.div₀ (by fun_prop) (by fun_prop)
    intro t ht
    have hreal := congrArg Complex.re ht
    simp at hreal
    exact hc.ne' hreal
  have hg : Continuous g := Complex.continuous_re.comp hcpx
  have hpcont : Continuous p :=
    continuous_const.div₀ (by fun_prop) fun t => (hp t).ne'
  have hre (t : ℝ) :
      g t = (Real.cos (a*t) * c + Real.sin (a*t) * t) / (c^2 + t^2) := by
    simp [g, f, Complex.div_re, Complex.normSq_apply, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, pow_two, -Complex.ofReal_mul] <;> ring
  have him (t : ℝ) :
      (f t).im = (Real.sin (a*t) * c - Real.cos (a*t) * t) / (c^2 + t^2) := by
    simp [f, Complex.div_im, Complex.normSq_apply, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, pow_two, -Complex.ofReal_mul] <;> ring
  have hodd (t : ℝ) : (f (-t)).im = -(f t).im := by
    rw [him, him]
    simp only [mul_neg, Real.sin_neg, Real.cos_neg, neg_sq]
    ring
  have hfint : IntervalIntegrable f volume (-T) T := hcpx.intervalIntegrable _ _
  have hreal : (∫ t in -T..T, f t) = ((∫ t in -T..T, g t : ℝ) : ℂ) := by
    apply Complex.ext
    · rw [Complex.ofReal_re]
      have hmap := intervalIntegral.intervalIntegral_re hfint
      change (∫ t in -T..T, (f t).re) = (∫ t in -T..T, f t).re at hmap
      exact hmap.symm
    · have himap := intervalIntegral.intervalIntegral_im hfint
      change (∫ t in -T..T, (f t).im) = (∫ t in -T..T, f t).im at himap
      rw [Complex.ofReal_im, ← himap]
      have h := intervalIntegral.integral_comp_neg (a := -T) (b := T) (fun t => (f t).im)
      simp only [neg_neg, hodd, intervalIntegral.integral_neg] at h
      linarith only [h]
  have hab : -T ≤ T := by linarith
  have hsmall (t : ℝ) (ht : t ∈ Set.Icc (-T) T) : |a * t| ≤ 1 := by
    rw [abs_mul]
    have ht' : |t| ≤ T := abs_le.mpr ⟨ht.1, ht.2⟩
    exact (mul_le_mul_of_nonneg_left ht' (abs_nonneg a)).trans (by simpa [mul_comm] using ha)
  have hcos (t : ℝ) (ht : t ∈ Set.Icc (-T) T) : 0 ≤ Real.cos (a*t) := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hsmall t ht)
    apply Real.cos_nonneg_of_neg_pi_div_two_le_of_le <;> linarith [Real.pi_gt_three]
  have hterm (t : ℝ) : |Real.sin (a*t) * t| ≤ |a| * (c^2 + t^2) := by
    rw [abs_mul]
    calc
      |Real.sin (a * t)| * |t| ≤ |a * t| * |t| :=
        mul_le_mul_of_nonneg_right Real.abs_sin_le_abs (abs_nonneg t)
      _ = |a| * t^2 := by rw [abs_mul, mul_assoc, ← pow_two, sq_abs]
      _ ≤ |a| * (c^2 + t^2) := by gcongr; nlinarith [sq_nonneg c]
  have hpoint (t : ℝ) (ht : t ∈ Set.Icc (-T) T) : |g t| ≤ p t + |a| := by
    rw [hre, abs_div, abs_of_pos (hp t)]
    apply (div_le_iff₀ (hp t)).mpr
    have hnum := abs_add_le (Real.cos (a*t) * c) (Real.sin (a*t) * t)
    rw [abs_of_nonneg (mul_nonneg (hcos t ht) hc.le)] at hnum
    have hct := mul_le_mul_of_nonneg_right (Real.cos_le_one (a*t)) hc.le
    dsimp [p]
    rw [add_mul, div_mul_cancel₀ _ (hp t).ne']
    linarith only [hnum, hct, hterm t]
  have hpint : (∫ t in -T..T, p t) = 2 * Real.arctan (T / c) := by
    have hval := perronKernel_one_eq_arctan_ratio (T := T) hc
    have hval' := congrArg Complex.re hval
    let f₀ (t : ℝ) : ℂ := (1 : ℂ) / ((c : ℂ) + Complex.I * t)
    have hfi : IntervalIntegrable f₀ volume (-T) T :=
      (inv_line_continuous c hc).intervalIntegrable (-T) T
    have heq : (fun t => (f₀ t).re) = p := by
      funext t
      simp [f₀, p, Complex.normSq_apply, pow_two]
    simp only [perronKernel, Complex.ofReal_one, Complex.one_cpow, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hval'
    change (1 / (2 * Real.pi)) * (∫ t in -T..T, f₀ t).re =
      Real.arctan (T / c) / Real.pi at hval'
    have hmap := intervalIntegral.intervalIntegral_re hfi
    change (∫ t in -T..T, (f₀ t).re) = (∫ t in -T..T, f₀ t).re at hmap
    rw [← hmap, heq] at hval'
    field_simp [Real.pi_ne_zero] at hval'
    linarith only [hval']
  have hnorm : |∫ t in -T..T, g t| ≤ 2 * Real.arctan (T / c) + (2*T)*|a| := by
    calc
      |∫ t in -T..T, g t| ≤ ∫ t in -T..T, |g t| := by
        simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm
          (f := g) hab
      _ ≤ ∫ t in -T..T, p t + |a| :=
        intervalIntegral.integral_mono_on hab
          (hg.abs.intervalIntegrable _ _) ((hpcont.add continuous_const).intervalIntegrable _ _) hpoint
      _ = 2 * Real.arctan (T / c) + (2*T)*|a| := by
        rw [intervalIntegral.integral_add (hpcont.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _), hpint, intervalIntegral.integral_const]
        simp only [smul_eq_mul]
        ring
  let r := (1 / (2 * Real.pi)) * (∫ t in -T..T, g t)
  refine ⟨r, ?_, ?_, ?_⟩
  · change ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ t in -T..T, f t) = _
    rw [hreal]
    simp only [r, Complex.ofReal_mul]
  · dsimp [r]
    rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * Real.pi))]
    have hlarge : |∫ t in -T..T, g t| ≤ 2 * Real.pi := by
      nlinarith only [hnorm, Real.arctan_lt_pi_div_two (T / c), ha, Real.pi_gt_three]
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    simpa using hlarge
  · intro ha₀
    apply mul_nonneg (by positivity)
    apply intervalIntegral.integral_nonneg hab
    intro t ht
    have hsin : 0 ≤ Real.sin (a * t) * t := by
      by_cases ht₀ : 0 ≤ t
      · exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg ha₀ ht₀)
          (by linarith [(abs_le.mp (hsmall t ht)).2, Real.pi_gt_three])) ht₀
      · have hsin' := Real.sin_nonneg_of_nonneg_of_le_pi
          (show 0 ≤ -(a * t) from neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ha₀ (le_of_not_ge ht₀)))
          (by linarith [(abs_le.mp (hsmall t ht)).1, Real.pi_gt_three])
        rw [Real.sin_neg] at hsin'
        exact mul_nonneg_of_nonpos_of_nonpos (neg_nonneg.mp hsin') (le_of_not_ge ht₀)
    rw [hre]
    exact div_nonneg (add_nonneg (mul_nonneg (hcos t ht) hc.le) hsin) (hp t).le

end PrimesRestrictedDigits



/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-truncated-perron-formula/ -/


namespace CrowdSharp.Lemmas

/-- Explicit truncated Perron integral kernel error for a single term (x/n)^c. -/
def perron_kernel_spec : Prop :=
  ∀ (y c T : ℝ),
    0 < y → y ≠ 1 → 0 < c → 0 < T →
    ‖((1 : ℂ) / (2 * Real.pi * Complex.I)) *
        (∫ t in Set.Icc (-T) T,
          Complex.I * (y : ℂ) ^ (Complex.mk c t) / (Complex.mk c t)) -
      (if 1 < y then (1 : ℂ) else 0)‖ ≤
      (y ^ c) * min 1 (1 / (T * |Real.log y|))


end CrowdSharp.Lemmas


open Complex MeasureTheory Set
open scoped Interval

namespace PrimesRestrictedDigits

private theorem perronKernel_real_branch
    {y c T : ℝ} (hy : 0 < y) (hc : 0 < c) (hT : 0 < T)
    (hsmall : T * |Real.log y| ≤ 1) :
    ‖perronKernel y c T - (if 1 < y then (1 : ℂ) else 0)‖ ≤ y^c := by
  obtain ⟨r, hr, hrnorm, hrpos⟩ := logKernel_near hc hT hsmall
  have hsplit (t : ℝ) :
      (y : ℂ) ^ ((c : ℂ) + Complex.I * t) / ((c : ℂ) + Complex.I * t) =
        (↑(y ^ c : ℝ) : ℂ) *
          (Complex.exp (((Real.log y * t : ℝ) : ℂ) * Complex.I) /
            ((c : ℂ) + Complex.I * t)) := by
    rw [Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hy.ne'), ← Complex.ofReal_cpow hy.le,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
      ← Complex.ofReal_log hy.le, Complex.ofReal_mul, mul_div_assoc]
    congr 3
    ring
  have hk : perronKernel y c T = (↑(y^c*r : ℝ) : ℂ) := by
    unfold perronKernel
    simp_rw [hsplit]
    rw [intervalIntegral.integral_const_mul, mul_left_comm, hr, Complex.ofReal_mul]
  rw [hk]
  by_cases h : 1 < y
  · rw [if_pos h, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hyc : 1 ≤ y^c := Real.one_le_rpow h.le hc.le
    have hr₀ := hrpos (Real.log_pos h).le
    have hr₁ := (abs_le.mp hrnorm).2
    apply abs_le.mpr
    constructor
    · linarith only [mul_nonneg (Real.rpow_nonneg hy.le c) hr₀, hyc]
    · linarith only [mul_le_mul_of_nonneg_left hr₁ (Real.rpow_nonneg hy.le c)]
  · rw [if_neg h, sub_zero, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hy.le c)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hrnorm (Real.rpow_nonneg hy.le c)

theorem perronKernel_bound
    {y c T : ℝ} (hy : 0 < y) (hy1 : y ≠ 1) (hc : 0 < c) (hT : 0 < T) :
    ‖perronKernel y c T - (if 1 < y then (1 : ℂ) else 0)‖ ≤
      (y ^ c) * min 1 (1 / (T * |Real.log y|)) := by
  have ha : 0 < |Real.log y| := abs_pos.mpr ((Real.log_ne_zero_of_pos_of_ne_one hy hy1))
  let D := T * |Real.log y|
  have hD : 0 < D := mul_pos hT ha
  have hfar : ‖perronKernel y c T - (if 1 < y then (1 : ℂ) else 0)‖ ≤
      (y ^ c) / (Real.pi * D) := by
    rcases lt_or_gt_of_ne hy1 with h | h
    · rw [if_neg h.not_gt, sub_zero]
      have hu := norm_perronKernel_lowBase_le hy h hc hT
      simpa only [D, abs_of_neg (Real.log_neg hy h), mul_assoc] using hu
    · rw [if_pos h]
      have hu := norm_perronKernel_sub_one_highBase_le h hc hT
      simpa only [D, abs_of_pos (Real.log_pos h), mul_assoc] using hu
  have hdiv : (y ^ c) / (Real.pi * D) ≤ (y ^ c) / D :=
    div_le_div_of_nonneg_left (Real.rpow_nonneg hy.le c) hD
      (le_mul_of_one_le_left hD.le (by linarith [Real.pi_gt_three]))
  by_cases hs : D ≤ 1
  · rw [min_eq_left ((le_div_iff₀ hD).mpr (by simpa using hs)), mul_one]
    exact perronKernel_real_branch hy hc hT hs
  · have hDi : 1 / D ≤ 1 := (div_le_iff₀ hD).mpr (by simpa using (le_of_not_ge hs))
    change _ ≤ (y ^ c) * min 1 (1 / D)
    rw [min_eq_right hDi, mul_one_div]
    exact hfar.trans hdiv

end PrimesRestrictedDigits

namespace CrowdSharp.Lemmas

theorem target_lemma : perron_kernel_spec := by
  intro y c T hy hy1 hc hT
  have hab : -T ≤ T := by linarith
  have hline (t : ℝ) : Complex.mk c t = (c : ℂ) + Complex.I * t := by
    apply Complex.ext <;> simp
  have hidentity :
      ((1 : ℂ) / (2 * Real.pi * Complex.I)) *
        (∫ t in Set.Icc (-T) T,
          Complex.I * (y : ℂ) ^ (Complex.mk c t) / (Complex.mk c t)) =
        PrimesRestrictedDigits.perronKernel y c T := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
    simp_rw [hline, mul_div_assoc]
    rw [intervalIntegral.integral_const_mul, PrimesRestrictedDigits.perronKernel]
    push_cast
    field_simp [Real.pi_ne_zero, Complex.I_ne_zero]
  rw [hidentity]
  exact PrimesRestrictedDigits.perronKernel_bound hy hy1 hc hT

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma


/-
License for the adapted FormalPantheon source above, commit 5b7e1288f08bcfbd31470851660f51ed9d931462.
Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
-/

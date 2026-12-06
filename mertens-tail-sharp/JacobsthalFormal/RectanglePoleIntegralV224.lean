import JacobsthalFormal.ZetaRegularizedContourShiftV224
import Mathlib.Analysis.Complex.RealDeriv

/-! Explicit evaluation of the simple-pole integral around a rectangle, using
real arctangent and logarithm primitives and checking all four side signs. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace JacobsthalFormal
open MeasureTheory
noncomputable section

private theorem vertical_ne_zero {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    perronVertical r t ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  exact hr (by simpa using this)

theorem rectanglePole_vertical_continuous {r : ℝ} (hr : r ≠ 0) :
    Continuous (fun t : ℝ => 1/perronVertical r t) := by
  have hc : Continuous (fun _ : ℝ => (1 : ℂ)) := continuous_const
  exact hc.div (perronVertical_continuous r) (vertical_ne_zero hr)

theorem rectanglePole_horizontal_continuous {t : ℝ} (ht : t ≠ 0) :
    Continuous (fun r => 1/(perronVertical r t-1)) := by
  apply continuous_const.div
    ((Complex.continuous_ofReal.add continuous_const).sub continuous_const)
  intro r h
  have := congrArg Complex.im h
  exact ht (by simpa using this)

private def verticalPolePrimitive (r t : ℝ) : ℂ :=
  (Real.arctan (t/r) : ℂ) - Complex.I/2*(Real.log (r^2+t^2) : ℂ)

private theorem verticalPolePrimitive_deriv {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    HasDerivAt (verticalPolePrimitive r) (1/perronVertical r t) t := by
  have hq : 0 < r^2+t^2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hr) (sq_nonneg t)
  have ha := ((hasDerivAt_id t).div_const r).arctan.ofReal_comp
  have hl := (((hasDerivAt_const t (r^2)).add ((hasDerivAt_id t).pow 2)).log hq.ne').ofReal_comp
  have h := ha.sub (hl.const_mul (Complex.I/2))
  convert h using 1
  · funext y
    rfl
  · simp only [id_eq, Pi.add_apply, Pi.pow_apply, Nat.reduceSub, pow_one, zero_add, mul_one]
    unfold perronVertical
    push_cast
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    have hqC : (r : ℂ)^2+(t : ℂ)^2 ≠ 0 := by exact_mod_cast hq.ne'
    have hd := vertical_ne_zero hr t
    dsimp [perronVertical] at hd
    field_simp [hrC, hqC, hd]
    <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- The imaginary logarithm terms cancel at the symmetric endpoints. -/
theorem rectanglePole_vertical_integral {r : ℝ} (hr : r ≠ 0) (T : ℝ) :
    (∫ t in -T..T, 1/perronVertical r t) = 2*(Real.arctan (T/r) : ℂ) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => verticalPolePrimitive_deriv hr t)
    ((rectanglePole_vertical_continuous hr).intervalIntegrable _ _)]
  simp [verticalPolePrimitive, Real.arctan_neg, neg_div]
  ring

private theorem horizontalPoleDifference_deriv {T : ℝ} (hT : T ≠ 0) (r : ℝ) :
    HasDerivAt (fun u : ℝ => 2*Complex.I*(Real.arctan ((u-1)/T) : ℂ))
      (1/(perronVertical r (-T)-1)-1/(perronVertical r T-1)) r := by
  have hq : 0 < (r-1)^2+T^2 := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hT)
  have ha : HasDerivAt (fun u : ℝ => Real.arctan ((u-1)/T))
      (T/((r-1)^2+T^2)) r := by
    convert (((hasDerivAt_id r).sub_const 1).div_const T).arctan using 1
    · funext u
      rfl
    · simp only [id_eq]
      field_simp [hT, hq.ne'] <;> ring
  have h := ha.ofReal_comp.const_mul (2*Complex.I)
  convert h using 1
  dsimp [perronVertical]
  push_cast
  simp only [neg_mul, ← sub_eq_add_neg]
  have hp : (r : ℂ)-(T : ℂ)*Complex.I-1 ≠ 0 := by
    intro he
    have := congrArg Complex.im he
    simp at this
    exact hT this
  have hm : (r : ℂ)+(T : ℂ)*Complex.I-1 ≠ 0 := by
    intro he
    have := congrArg Complex.im he
    simp at this
    exact hT this
  have hqC : ((r : ℂ)-1)^2+(T : ℂ)^2 ≠ 0 := by exact_mod_cast hq.ne'
  field_simp [hp, hm, hqC]
  ring_nf
  rw [show Complex.I^3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring]
  ring

theorem rectanglePole_horizontal_difference {T : ℝ} (hT : T ≠ 0) (a b : ℝ) :
    (∫ r in a..b, 1/(perronVertical r (-T)-1)) -
      (∫ r in a..b, 1/(perronVertical r T-1)) =
        2*Complex.I*((Real.arctan ((b-1)/T) : ℂ)-(Real.arctan ((a-1)/T) : ℂ)) := by
  have hl : IntervalIntegrable (fun r => 1/(perronVertical r (-T)-1)) volume a b :=
    (rectanglePole_horizontal_continuous (neg_ne_zero.mpr hT)).intervalIntegrable a b
  have hu : IntervalIntegrable (fun r => 1/(perronVertical r T-1)) volume a b :=
    (rectanglePole_horizontal_continuous hT).intervalIntegrable a b
  rw [← intervalIntegral.integral_sub hl hu,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => horizontalPoleDifference_deriv hT r)
      (hl.sub hu)]
  ring

/-- Counterclockwise integral of the actual simple pole, with the pole inside. -/
theorem rectanglePole_boundary_integral {a b T : ℝ}
    (ha : a < 1) (hb : 1 < b) (hT : 0 < T) :
    perronRectangleBoundary (fun s => 1/(s-1)) a b T = 2*(Real.pi : ℂ)*Complex.I := by
  have hav : ∀ t, perronVertical a t-1 = perronVertical (a-1) t := by
    intro t
    simp only [perronVertical, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hbv : ∀ t, perronVertical b t-1 = perronVertical (b-1) t := by
    intro t
    simp only [perronVertical, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hpa := Real.arctan_inv_of_neg (div_neg_of_neg_of_pos (sub_neg.mpr ha) hT)
  have hpb := Real.arctan_inv_of_pos (div_pos (sub_pos.mpr hb) hT)
  rw [inv_div] at hpa hpb
  unfold perronRectangleBoundary
  rw [rectanglePole_horizontal_difference hT.ne',
    show (fun t => 1/(perronVertical b t-1)) = (fun t => 1/perronVertical (b-1) t) by funext t; rw [hbv],
    show (fun t => 1/(perronVertical a t-1)) = (fun t => 1/perronVertical (a-1) t) by funext t; rw [hav],
    rectanglePole_vertical_integral (sub_ne_zero.mpr hb.ne'),
    rectanglePole_vertical_integral (sub_ne_zero.mpr ha.ne), hpa, hpb]
  push_cast
  ring

end
end JacobsthalFormal

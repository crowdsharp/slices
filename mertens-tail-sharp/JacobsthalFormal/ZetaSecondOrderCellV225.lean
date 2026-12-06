import JacobsthalFormal.ZetaEulerCellV224

/-! Second-order trapezoidal Bernoulli--Euler--Maclaurin cells extending the
entire cell series across the full critical strip to Re(s) > -1 without the
functional equation or contour integration. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Set MeasureTheory intervalIntegral
open scoped BigOperators
noncomputable section

/-- Second-order trapezoidal Euler cell on [n+1, n+2]. -/
def zetaEulerCell2 (n : ℕ) (s : ℂ) : ℂ :=
  ((s-1)/2)*((n+1:ℂ)^(-s)+(n+2:ℂ)^(-s))+(n+2:ℂ)^(1-s)-(n+1:ℂ)^(1-s)

theorem zetaEulerCell2_differentiable (n : ℕ) : Differentiable ℂ (zetaEulerCell2 n) := by
  have h1 : (n+1:ℂ) ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
  have h2 : (n+2:ℂ) ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
  exact (((differentiable_id.sub_const 1).div_const 2).mul
    ((differentiable_id.neg.const_cpow (.inl h1)).add
      (differentiable_id.neg.const_cpow (.inl h2)))).add
    (((differentiable_const (1:ℂ)).sub differentiable_id).const_cpow (.inl h2)) |>.sub
    (((differentiable_const (1:ℂ)).sub differentiable_id).const_cpow (.inl h1))

theorem zetaEulerCell2_one (n : ℕ) : zetaEulerCell2 n 1 = 0 := by
  simp [zetaEulerCell2]

theorem zetaEulerCell2_zero (n : ℕ) : zetaEulerCell2 n 0 = 0 := by
  simp only [zetaEulerCell2, sub_zero, zero_sub, neg_zero, Complex.cpow_zero, Complex.cpow_one]
  ring

theorem zetaEulerCell2_neg_one (n : ℕ) : zetaEulerCell2 n (-1) = 0 := by
  have h1 : (n+1:ℂ) ≠ 0 := by exact_mod_cast (show n+1 ≠ 0 by omega)
  have h2 : (n+2:ℂ) ≠ 0 := by exact_mod_cast (show n+2 ≠ 0 by omega)
  unfold zetaEulerCell2
  rw [show (-1:ℂ)-1 = -2 by norm_num, neg_neg,
    show (1:ℂ)-(-1) = 1+1 by ring,
    Complex.cpow_add _ _ h2, Complex.cpow_add _ _ h1,
    Complex.cpow_one, Complex.cpow_one]
  ring

/-- Division-free complex antiderivative for the Peano--Bernoulli kernel on Re(z) > 0. -/
def zetaEulerCell2ComplexPrimitive (n : ℕ) (s z : ℂ) : ℂ :=
  z^(1-s) + ((s-1)/2)*(2*z-(2*(n:ℂ)+3))*z^(-s) -
    ((s-1)*s/2)*(z-((n:ℂ)+1))*(((n:ℂ)+2)-z)*z^(-s-1)

def zetaEulerCell2Primitive (n : ℕ) (s : ℂ) (x : ℝ) : ℂ :=
  zetaEulerCell2ComplexPrimitive n s (x:ℂ)

theorem zetaEulerCell2Primitive_endpoints (n : ℕ) (s : ℂ) :
    zetaEulerCell2Primitive n s (n+2) - zetaEulerCell2Primitive n s (n+1) =
      zetaEulerCell2 n s := by
  unfold zetaEulerCell2Primitive zetaEulerCell2ComplexPrimitive zetaEulerCell2
  push_cast
  ring

private theorem zetaEulerCell2ComplexPrimitive_hasDeriv {z : ℂ}
    (hz : z ∈ Complex.slitPlane) (n : ℕ) (s : ℂ) :
    HasDerivAt (zetaEulerCell2ComplexPrimitive n s)
      (((s-1)*s*(s+1)/2)*(z-((n:ℂ)+1))*(((n:ℂ)+2)-z)*z^(-s-2)) z := by
  have hp1 : HasDerivAt (fun w : ℂ => w^(1-s)) ((1-s)*z^(-s)) z := by
    convert (hasDerivAt_id z).cpow_const (c := 1-s) hz using 1 <;> simp only [id_eq]
    rw [show 1-s-1 = -s by ring]
    ring
  have hp2 : HasDerivAt (fun w : ℂ => w^(-s)) (-s*z^(-s-1)) z := by
    simpa using (hasDerivAt_id z).cpow_const (c := -s) hz
  have hp3 : HasDerivAt (fun w : ℂ => w^(-s-1)) ((-s-1)*z^(-s-2)) z := by
    convert (hasDerivAt_id z).cpow_const (c := -s-1) hz using 1 <;> simp only [id_eq]
    rw [show -s-1-1 = -s-2 by ring]
    ring
  have hlin : HasDerivAt (fun w : ℂ => 2*w-(2*(n:ℂ)+3)) 2 z := by
    convert ((hasDerivAt_id z).const_mul 2).sub_const (2*(n:ℂ)+3) using 1 <;> simp [id_eq] <;> ring
  have hquad : HasDerivAt (fun w : ℂ => (w-((n:ℂ)+1))*(((n:ℂ)+2)-w))
      ((((n:ℂ)+2)-z)-(z-((n:ℂ)+1))) z := by
    convert ((hasDerivAt_id z).sub_const ((n:ℂ)+1)).mul
      ((hasDerivAt_const z ((n:ℂ)+2)).sub (hasDerivAt_id z)) using 1
    · funext t
      rfl
    · simp only [id_eq, Pi.sub_apply, Pi.mul_apply]
      ring
  unfold zetaEulerCell2ComplexPrimitive
  convert (hp1.add ((hlin.const_mul ((s-1)/2)).mul hp2)).sub
    ((hquad.const_mul ((s-1)*s/2)).mul hp3) using 1
  · funext w
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
    ring
  · ring

theorem zetaEulerCell2Primitive_hasDeriv {x : ℝ} (hx : 0 < x) (n : ℕ) (s : ℂ) :
    HasDerivAt (zetaEulerCell2Primitive n s)
      (((s-1)*s*(s+1)/2)*((x:ℂ)-((n:ℂ)+1))*(((n:ℂ)+2)-(x:ℂ))*(x:ℂ)^(-s-2)) x := by
  have hslit : (x:ℂ) ∈ Complex.slitPlane := by simp [Complex.slitPlane, hx]
  exact (zetaEulerCell2ComplexPrimitive_hasDeriv hslit n s).comp_ofReal

private theorem zetaEulerCell2_kernel_continuousOn (n : ℕ) (s : ℂ) :
    ContinuousOn (fun x : ℝ =>
      ((x:ℂ)-((n:ℂ)+1))*(((n:ℂ)+2)-(x:ℂ))*(x:ℂ)^(-s-2)) (uIcc (n+1:ℝ) (n+2)) := by
  apply continuousOn_of_forall_continuousAt
  intro x hx
  rw [uIcc_of_le (by linarith : (n+1:ℝ) ≤ n+2)] at hx
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity : (0:ℝ) < n+1) hx.1
  have hc1 : ContinuousAt (fun y : ℝ => ((y:ℂ)-((n:ℂ)+1))*(((n:ℂ)+2)-(y:ℂ))) x :=
    ((Complex.continuous_ofReal.continuousAt.sub continuousAt_const).mul
      (continuousAt_const.sub Complex.continuous_ofReal.continuousAt))
  have hc2 : ContinuousAt (fun y : ℝ => (y:ℂ)^(-s-2)) x :=
    (((hasDerivAt_id (x:ℂ)).cpow_const (c := -s-2)
      (by simp [Complex.slitPlane, hx0])).comp_ofReal).continuousAt
  exact hc1.mul hc2

/-- Division-free second-order Peano--Bernoulli integral representation, valid for all s in C. -/
theorem zetaEulerCell2_integral (n : ℕ) (s : ℂ) :
    zetaEulerCell2 n s = ((s-1)*s*(s+1)/2)*
      ∫ x : ℝ in (n+1)..(n+2), ((x:ℂ)-(n+1))*((n+2)-(x:ℂ))*(x:ℂ)^(-s-2) := by
  have hint : IntervalIntegrable
      (fun x : ℝ => ((x:ℂ)-((n:ℂ)+1))*(((n:ℂ)+2)-(x:ℂ))*(x:ℂ)^(-s-2))
      volume (n+1) (n+2) :=
    (zetaEulerCell2_kernel_continuousOn n s).intervalIntegrable
  have hd : ∀ x ∈ uIcc (n+1:ℝ) (n+2),
      HasDerivAt (zetaEulerCell2Primitive n s)
        (((s-1)*s*(s+1)/2)*(((x:ℂ)-((n:ℂ)+1))*(((n:ℂ)+2)-(x:ℂ))*(x:ℂ)^(-s-2))) x := by
    intro x hx
    rw [uIcc_of_le (by linarith : (n+1:ℝ) ≤ n+2)] at hx
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity : (0:ℝ) < n+1) hx.1
    convert zetaEulerCell2Primitive_hasDeriv hx0 n s using 1
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hint.const_mul ((s-1)*s*(s+1)/2))
  rw [intervalIntegral.integral_const_mul, zetaEulerCell2Primitive_endpoints] at h
  simpa using h.symm

/-- Exact beta-kernel integral on [n+1, n+2]. -/
theorem bernoulliKernel_integral (n : ℕ) :
    (∫ x : ℝ in (n+1)..(n+2), (x-(n+1))*((n+2)-x)) = 1/6 := by
  have hc : Continuous (fun x : ℝ => (x-(n+1))*((n+2)-x)) :=
    (continuous_id.sub continuous_const).mul (continuous_const.sub continuous_id)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (n+1:ℝ)) (b := n+2)
    (f := fun x : ℝ => (x-(n+1))^2/2 - (x-(n+1))^3/3)
    (f' := fun x : ℝ => (x-(n+1))*((n+2)-x))
    (fun x _ => by
      convert ((((hasDerivAt_id x).sub_const (n+1:ℝ)).pow 2).div_const 2).sub
        ((((hasDerivAt_id x).sub_const (n+1:ℝ)).pow 3).div_const 3) using 1
      · funext t
        rfl
      · simp only [id_eq]
        ring)
    (hc.intervalIntegrable _ _)
  rw [h]
  ring

/-- Summable O((n+1)^(-sigma-2)) bound across the entire critical strip Re(s) > -1. -/
theorem zetaEulerCell2_norm_bound {s : ℂ} (hs : -1 < s.re) (n : ℕ) :
    ‖zetaEulerCell2 n s‖ ≤ (1/12:ℝ)*‖s-1‖*‖s‖*‖s+1‖*(n+1:ℝ)^(-s.re-2) := by
  rw [zetaEulerCell2_integral, norm_mul]
  have hn0 : (0:ℝ) < n+1 := by positivity
  have hc : Continuous (fun x : ℝ => (n+1:ℝ)^(-s.re-2)*((x-(n+1))*((n+2)-x))) :=
    continuous_const.mul ((continuous_id.sub continuous_const).mul (continuous_const.sub continuous_id))
  have hint := intervalIntegral.norm_integral_le_of_norm_le
    (μ := volume)
    (a := (n+1:ℝ)) (b := n+2)
    (f := fun x : ℝ => ((x:ℂ)-(n+1))*((n+2)-(x:ℂ))*(x:ℂ)^(-s-2))
    (g := fun x : ℝ => (n+1:ℝ)^(-s.re-2)*((x-(n+1))*((n+2)-x)))
    (by linarith)
    (by
      filter_upwards [] with x
      intro hx
      have hx0 : 0 < x := lt_of_lt_of_le hn0 hx.1.le
      have hker_nonneg : 0 ≤ (x-(n+1))*((n+2)-x) :=
        mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])
      have hcast : ((x:ℂ)-(n+1))*((n+2)-(x:ℂ)) = (((x-(n+1))*((n+2)-x):ℝ):ℂ) := by
        push_cast; ring
      rw [hcast, norm_mul, Complex.norm_real, Real.norm_of_nonneg hker_nonneg,
        Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      simp only [Complex.sub_re, Complex.neg_re, Complex.re_ofNat]
      exact (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hn0 hx.1.le (by linarith)) hker_nonneg).trans_eq (by ring))
    (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, bernoulliKernel_integral] at hint
  have h2norm : ‖(2:ℂ)‖ = 2 := by norm_num
  have hpre : ‖(s-1)*s*(s+1)/(2:ℂ)‖ = (1/2:ℝ)*‖s-1‖*‖s‖*‖s+1‖ := by
    rw [norm_div, norm_mul, norm_mul, h2norm]
    ring
  rw [hpre]
  exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq (by ring)

theorem zetaEulerCell2_summable {s : ℂ} (hs : -1 < s.re) :
    Summable (fun n => zetaEulerCell2 n s) := by
  have h : Summable (fun n : ℕ => (n+1:ℝ)^(-s.re-2)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -s.re-2 < -1))
  apply Summable.of_norm
  exact (h.mul_left ((1/12:ℝ)*‖s-1‖*‖s‖*‖s+1‖)).of_nonneg_of_le
    (fun _ => norm_nonneg _) (zetaEulerCell2_norm_bound hs)

end
end JacobsthalFormal

import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Complex.ExponentialBounds

section

/-! The pole-removed zeta function, second-order Euler cells, and the first
Stieltjes constant. Extracted from EulerCellRH's zeta modules V224–V226. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace JacobsthalFormal
open Set Filter MeasureTheory intervalIntegral Metric
open scoped BigOperators Topology

noncomputable section

def zetaPoleRemoved : ℂ → ℂ := Function.update (fun s => (s-1)*riemannZeta s) 1 1

private theorem poleRemoved_differentiableAt_of_ne {s : ℂ} (hs : s ≠ 1) :
    DifferentiableAt ℂ zetaPoleRemoved s := by
  apply DifferentiableAt.congr_of_eventuallyEq
    ((differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs))
  filter_upwards [eventually_ne_nhds hs] with z hz
  exact Function.update_of_ne hz _ _

/-- The pole-removed function is analytic also at 1, using the proved residue. -/
theorem zetaPoleRemoved_differentiable : Differentiable ℂ zetaPoleRemoved := by
  intro s
  by_cases hs : s = 1
  · subst s
    apply (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
      (f := zetaPoleRemoved) ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact poleRemoved_differentiableAt_of_ne hz
    · simpa only [zetaPoleRemoved, continuousAt_update_same] using riemannZeta_residue_one
  · exact poleRemoved_differentiableAt_of_ne hs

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

def zetaEulerRegularized2 (s : ℂ) : ℂ :=
  (s+1)/2 + ∑' n, zetaEulerCell2 n s

def zetaEulerApprox2 (N : ℕ) (s : ℂ) : ℂ :=
  (s+1)/2 + ∑ n ∈ Finset.range N, zetaEulerCell2 n s

private theorem sum_zetaEulerCell2_differentiable (N : ℕ) :
    Differentiable ℂ (fun s => ∑ n ∈ Finset.range N, zetaEulerCell2 n s) := by
  induction N with
  | zero => simpa using differentiable_const (0:ℂ)
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (zetaEulerCell2_differentiable N)

theorem zetaEulerApprox2_differentiable (N : ℕ) :
    Differentiable ℂ (zetaEulerApprox2 N) :=
  ((differentiable_id.add_const 1).div_const 2).add (sum_zetaEulerCell2_differentiable N)

theorem zetaEulerRegularized2_differentiableAt {s : ℂ} (hs : -1 < s.re) :
    DifferentiableAt ℂ zetaEulerRegularized2 s := by
  let σ₀ : ℝ := (s.re - 1)/2
  have hσ₀_gt : -1 < σ₀ := by dsimp [σ₀]; linarith
  have hσ₀_lt : σ₀ < s.re := by dsimp [σ₀]; linarith
  let U : Set ℂ := {w | σ₀ < w.re ∧ ‖w-1‖ < ‖s-1‖+1 ∧ ‖w‖ < ‖s‖+1 ∧ ‖w+1‖ < ‖s+1‖+1}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).inter
        ((isOpen_lt continuous_norm continuous_const).inter
          (isOpen_lt (continuous_id.add continuous_const).norm continuous_const)))
  have hsU : s ∈ U := by
    dsimp [U]
    exact ⟨hσ₀_lt, by linarith, by linarith, by linarith⟩
  let C : ℝ := (1/12:ℝ)*(‖s-1‖+1)*(‖s‖+1)*(‖s+1‖+1)
  have hsum : Summable (fun n : ℕ => C*(n+1:ℝ)^(-σ₀-2)) := by
    have h : Summable (fun n : ℕ => (n+1:ℝ)^(-σ₀-2)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -σ₀-2 < -1))
    exact h.mul_left C
  have hb : ∀ n (w : ℂ), w ∈ U → ‖zetaEulerCell2 n w‖ ≤ C*(n+1:ℝ)^(-σ₀-2) := by
    intro n w hw
    have hw_re : -1 < w.re := lt_trans hσ₀_gt hw.1
    apply (zetaEulerCell2_norm_bound hw_re n).trans
    have hp1 : ‖w-1‖*‖w‖*‖w+1‖ ≤ (‖s-1‖+1)*(‖s‖+1)*(‖s+1‖+1) := by
      have h12 := mul_le_mul hw.2.1.le hw.2.2.1.le (norm_nonneg _) (by positivity)
      exact mul_le_mul h12 hw.2.2.2.le (norm_nonneg _) (by positivity)
    calc
      (1/12:ℝ)*‖w-1‖*‖w‖*‖w+1‖*(n+1:ℝ)^(-w.re-2) ≤ C*(n+1:ℝ)^(-w.re-2) := by
        dsimp only [C]
        have hrp : 0 ≤ (n+1:ℝ)^(-w.re-2) := Real.rpow_nonneg (by positivity) _
        have h12 : (1/12:ℝ)*(‖w-1‖*‖w‖*‖w+1‖) ≤ (1/12:ℝ)*((‖s-1‖+1)*(‖s‖+1)*(‖s+1‖+1)) :=
          mul_le_mul_of_nonneg_left hp1 (by norm_num)
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h12 hrp
      _ ≤ C*(n+1:ℝ)^(-σ₀-2) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le
            (by have := Nat.cast_nonneg (α := ℝ) n; linarith) (by linarith [hw.1]))
          (by dsimp [C]; positivity)
  have hd := Complex.differentiableOn_tsum_of_summable_norm hsum
    (fun n => (zetaEulerCell2_differentiable n).differentiableOn) hU hb
  exact (((differentiableAt_id.add_const 1).div_const 2)).add
    (hd.differentiableAt (hU.mem_nhds hsU))

/-- Finite telescoping identity for the second-order trapezoidal cells. -/
theorem zetaEulerCell2_partial_sum (N : ℕ) (s : ℂ) :
    zetaEulerApprox2 N s =
      (s-1)*(∑ n ∈ Finset.range N, (n+1:ℂ)^(-s)) +
        (N+1:ℂ)^(1-s) + ((s-1)/2)*(N+1:ℂ)^(-s) := by
  unfold zetaEulerApprox2
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, add_zero,
      Nat.cast_zero, Complex.cpow_neg, Complex.one_cpow]
    norm_num
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc, ih]
    simp only [zetaEulerCell2, Nat.cast_add, Nat.cast_one]
    have he : (N:ℂ)+1+1 = N+2 := by ring
    rw [he]
    ring

/-- Agreement with (s-1)*zeta(s) on the half-plane of absolute Dirichlet convergence. -/
theorem zetaEulerRegularized2_eq_right {s : ℂ} (hs : 1 < s.re) :
    zetaEulerRegularized2 s = zetaPoleRemoved s := by
  have hs_m1 : -1 < s.re := by linarith
  have ht : Tendsto (fun N : ℕ => (N+1:ℝ)) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hpow1 : Tendsto (fun N : ℕ => (N+1:ℂ)^(1-s)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h := (tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp ht
    convert h using 1
    ext N
    simpa only [Function.comp_apply, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
      Complex.sub_re, Complex.one_re, neg_sub] using
      Complex.norm_cpow_eq_rpow_re_of_pos (show (0:ℝ) < N+1 by positivity) (1-s)
  have hpow0 : Tendsto (fun N : ℕ => ((s-1)/2)*(N+1:ℂ)^(-s)) atTop (𝓝 0) := by
    have hp : Tendsto (fun N : ℕ => (N+1:ℂ)^(-s)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have h := (tendsto_rpow_neg_atTop (show 0 < s.re by linarith)).comp ht
      convert h using 1
      ext N
      simpa only [Function.comp_apply, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
        Complex.neg_re] using
        Complex.norm_cpow_eq_rpow_re_of_pos (show (0:ℝ) < N+1 by positivity) (-s)
    simpa only [mul_zero] using hp.const_mul ((s-1)/2)
  have hsum : Summable (fun n : ℕ => (n+1:ℂ)^(-s)) := by
    have h := (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
    simpa only [Nat.cast_add, Nat.cast_one, one_div, ← Complex.cpow_neg] using h
  have hval : (∑' n : ℕ, (n+1:ℂ)^(-s)) = riemannZeta s := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    simp only [one_div, Complex.cpow_neg]
  have hlim := ((hsum.hasSum.tendsto_sum_nat.const_mul (s-1)).add hpow1).add hpow0
  rw [hval, add_zero, add_zero] at hlim
  have hleft := (zetaEulerCell2_summable hs_m1).hasSum.tendsto_sum_nat.const_add ((s+1)/2)
  have he := tendsto_nhds_unique hleft
    (hlim.congr' (Eventually.of_forall (fun N => (zetaEulerCell2_partial_sum N s).symm)))
  have hne : s ≠ 1 := by intro h; simp [h] at hs
  simpa only [zetaEulerRegularized2, zetaPoleRemoved, Function.update_of_ne hne] using he

/-- Analytic uniqueness identifies the second-order series with G(s) across Re(s) > -1. -/
theorem zetaEulerRegularized2_eq_poleRemoved {s : ℂ} (hs : -1 < s.re) :
    zetaEulerRegularized2 s = zetaPoleRemoved s := by
  let U : Set ℂ := {z | -1 < z.re}
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hA : AnalyticOnNhd ℂ zetaEulerRegularized2 U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    exact fun z hz => (zetaEulerRegularized2_differentiableAt hz).differentiableWithinAt
  have hB : AnalyticOnNhd ℂ zetaPoleRemoved U :=
    fun z _ => zetaPoleRemoved_differentiable.analyticAt z
  have hconn : IsPreconnected U :=
    ((convex_Ioi (-1:ℝ)).linear_preimage Complex.reLm).isPreconnected
  have he : zetaEulerRegularized2 =ᶠ[𝓝 (2:ℂ)] zetaPoleRemoved := by
    filter_upwards [(isOpen_lt (f := fun _ : ℂ => (1 : ℝ)) continuous_const Complex.continuous_re).mem_nhds
      (show (2:ℂ) ∈ {b : ℂ | 1 < b.re} by norm_num)] with z hz
    exact zetaEulerRegularized2_eq_right hz
  exact hA.eqOn_of_preconnected_of_eventuallyEq hB hconn (by norm_num [U] : (2:ℂ) ∈ U) he hs

private theorem rpow_unit_step_le {m p : ℝ} (hm : 1 ≤ m) (hp : 1 < p) :
    (m+1)^(-p) ≤ (m^(1-p) - (m+1)^(1-p))/(p-1) := by
  have hm0 : 0 < m := by linarith
  have hcont : ContinuousOn (fun x : ℝ => x^(-p)) (uIcc m (m+1)) := by
    apply continuousOn_of_forall_continuousAt
    intro x hx
    rw [uIcc_of_le (by linarith)] at hx
    exact (continuousAt_id.rpow_const (.inl (by linarith [hx.1] : x ≠ 0)))
  have hmono := intervalIntegral.integral_mono_on (by linarith : m ≤ m+1)
    (intervalIntegrable_const (μ := volume)) (hcont.intervalIntegrable (μ := volume))
    (fun x hx => Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hm0 hx.1) hx.2 (by linarith))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := m) (b := m+1)
    (f := fun x : ℝ => -x^(1-p)/(p-1))
    (f' := fun x : ℝ => x^(-p))
    (fun x hx => by
      rw [uIcc_of_le (by linarith)] at hx
      have hx0 : 0 < x := lt_of_lt_of_le hm0 hx.1
      convert (((hasDerivAt_id x).rpow_const (p := 1-p) (.inl hx0.ne')).neg).div_const (p-1) using 1
      · funext t
        rfl
      · dsimp only [id_eq]
        rw [show 1-p-1 = -p by ring]
        field_simp [ne_of_gt (sub_pos.mpr hp)] <;> ring)
    hcont.intervalIntegrable
  rw [intervalIntegral.integral_const, show m+1-m = 1 by ring, one_smul, hint] at hmono
  exact hmono.trans_eq (by ring)

private theorem rpow_tail_prefix_telescope (N M : ℕ) (p : ℝ) :
    (∑ k ∈ Finset.range M, (((k+N:ℝ)^(1-p) - (k+1+N:ℝ)^(1-p))/(p-1))) =
      ((N:ℝ)^(1-p) - (M+N:ℝ)^(1-p))/(p-1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- Explicit integral-comparison bound for the shifted Dirichlet tail. -/
theorem rpow_tail_tsum_le {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 < p) :
    (∑' k : ℕ, (k+N+1:ℝ)^(-p)) ≤ 1/((p-1)*(N:ℝ)^(p-1)) := by
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  apply Real.tsum_le_of_sum_range_le (fun k => Real.rpow_nonneg (by positivity) _)
  intro M
  calc
    (∑ k ∈ Finset.range M, (k+N+1:ℝ)^(-p)) ≤
        ∑ k ∈ Finset.range M, (((k+N:ℝ)^(1-p) - (k+1+N:ℝ)^(1-p))/(p-1)) := by
      apply Finset.sum_le_sum
      intro k _
      have hkN : (1:ℝ) ≤ k+N := by
        have := Nat.cast_nonneg (α := ℝ) k
        linarith
      simpa only [add_assoc, add_comm (1:ℝ) (N:ℝ)] using rpow_unit_step_le hkN hp
    _ = ((N:ℝ)^(1-p) - (M+N:ℝ)^(1-p))/(p-1) := rpow_tail_prefix_telescope N M p
    _ ≤ (N:ℝ)^(1-p)/(p-1) := by
      apply div_le_div_of_nonneg_right _ (sub_pos.mpr hp).le
      linarith [Real.rpow_nonneg (show (0:ℝ) ≤ M+N by positivity) (1-p)]
    _ = 1/((p-1)*(N:ℝ)^(p-1)) := by
      rw [show 1-p = -(p-1) by ring, Real.rpow_neg (by positivity), one_div]
      simp only [div_eq_mul_inv, mul_inv_rev]

/-- Theorem 1.3(1): Explicit N-term second-order truncation error across Re(s) > -1. -/
theorem zetaPoleRemoved_approx2_error {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : -1 < s.re) :
    ‖zetaPoleRemoved s - zetaEulerApprox2 N s‖ ≤
      ‖s-1‖*‖s‖*‖s+1‖ / (12*(s.re+1)*(N:ℝ)^(s.re+1)) := by
  rw [← zetaEulerRegularized2_eq_poleRemoved hs]
  have hsum := zetaEulerCell2_summable hs
  have hsplit := hsum.sum_add_tsum_nat_add N
  have hrem : zetaEulerRegularized2 s - zetaEulerApprox2 N s =
      ∑' k : ℕ, zetaEulerCell2 (k+N) s := by
    unfold zetaEulerRegularized2 zetaEulerApprox2
    rw [← hsplit]
    ring
  rw [hrem]
  have htail_sum : Summable (fun k : ℕ => zetaEulerCell2 (k+N) s) :=
    (summable_nat_add_iff N).mpr hsum
  have hpow_sum : Summable (fun k : ℕ => (k+N+1:ℝ)^(-s.re-2)) := by
    have h : Summable (fun n : ℕ => (n+1:ℝ)^(-s.re-2)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -s.re-2 < -1))
    simpa only [Nat.cast_add, add_assoc] using (summable_nat_add_iff N).mpr h
  have hterm : ∀ k : ℕ, ‖zetaEulerCell2 (k+N) s‖ ≤
      ((1/12:ℝ)*‖s-1‖*‖s‖*‖s+1‖)*(k+N+1:ℝ)^(-s.re-2) := by
    intro k
    simpa only [Nat.cast_add, add_assoc] using zetaEulerCell2_norm_bound hs (k+N)
  have h1 := (norm_tsum_le_tsum_norm htail_sum.norm).trans
    (htail_sum.norm.tsum_le_tsum hterm (hpow_sum.mul_left _))
  rw [tsum_mul_left] at h1
  have h2 := rpow_tail_tsum_le hN (p := s.re+2) (by linarith)
  simp only [show -(s.re+2) = -s.re-2 by ring, show s.re+2-1 = s.re+1 by ring] at h2
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring))

private theorem approx2_error_on_half_disk {N : ℕ} (hN : 1 ≤ N) {w : ℂ}
    (hw : w ∈ closedBall (1:ℂ) (1/2)) :
    ‖zetaPoleRemoved w - zetaEulerApprox2 N w‖ ≤ 5/(48*(N:ℝ)^(3/2:ℝ)) := by
  have hd : ‖w-1‖ ≤ 1/2 := mem_closedBall_iff_norm.mp hw
  have hre : (1/2:ℝ) ≤ w.re := by
    have hr := RCLike.re_le_norm ((1:ℂ)-w)
    change ((1:ℂ)-w).re ≤ ‖(1:ℂ)-w‖ at hr
    rw [norm_sub_rev] at hr
    simp only [Complex.sub_re, Complex.one_re] at hr
    linarith
  have hs : -1 < w.re := by linarith
  have hw0 : ‖w‖ ≤ 3/2 := by
    have h := norm_add_le (w-1) (1:ℂ)
    rw [sub_add_cancel, norm_one] at h
    linarith
  have hw1 : ‖w+1‖ ≤ 5/2 := by
    have h := norm_add_le (w-1) (2:ℂ)
    have h2norm : ‖(2:ℂ)‖ = 2 := by norm_num
    rw [show w-1+(2:ℂ) = w+1 by ring, h2norm] at h
    linarith
  have hnum : ‖w-1‖*‖w‖*‖w+1‖ ≤ (15/8:ℝ) := by
    have h12 := mul_le_mul hd hw0 (norm_nonneg _) (by norm_num)
    have h123 := mul_le_mul h12 hw1 (norm_nonneg _) (by positivity)
    nlinarith
  have hNR : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hden : 12*(3/2:ℝ)*(N:ℝ)^(3/2:ℝ) ≤ 12*(w.re+1)*(N:ℝ)^(w.re+1) := by
    have hp := Real.rpow_le_rpow_of_exponent_le hNR (show (3/2:ℝ) ≤ w.re+1 by linarith)
    have hp0 : 0 < (N:ℝ)^(3/2:ℝ) := Real.rpow_pos_of_pos (by positivity) _
    nlinarith
  calc
    ‖zetaPoleRemoved w - zetaEulerApprox2 N w‖ ≤
        ‖w-1‖*‖w‖*‖w+1‖ / (12*(w.re+1)*(N:ℝ)^(w.re+1)) :=
      zetaPoleRemoved_approx2_error hN hs
    _ ≤ (15/8:ℝ) / (12*(3/2:ℝ)*(N:ℝ)^(3/2:ℝ)) := by
      exact div_le_div₀ (by norm_num) hnum (by positivity) hden
    _ = 5/(48*(N:ℝ)^(3/2:ℝ)) := by ring

/-- Second-derivative truncation bound at s = 1 (governing Stieltjes G''(1) = -2*gamma_1). -/
theorem zetaPoleRemoved_second_deriv_one_approx2_error {N : ℕ} (hN : 1 ≤ N) :
    ‖deriv (deriv zetaPoleRemoved) 1 - deriv (deriv (zetaEulerApprox2 N)) 1‖ ≤
      5/(3*(N:ℝ)^(3/2:ℝ)) := by
  let R : ℂ → ℂ := fun w => zetaPoleRemoved w - zetaEulerApprox2 N w
  have hR : Differentiable ℂ R :=
    zetaPoleRemoved_differentiable.sub (zetaEulerApprox2_differentiable N)
  have hR_an : AnalyticOnNhd ℂ R univ := fun z _ => hR.analyticAt z
  have hdR : Differentiable ℂ (deriv R) :=
    fun z => (hR_an.deriv z (mem_univ z)).differentiableAt
  have h1 : ∀ z, deriv R z = deriv zetaPoleRemoved z - deriv (zetaEulerApprox2 N) z :=
    fun z => ((zetaPoleRemoved_differentiable z).hasDerivAt.sub ((zetaEulerApprox2_differentiable N z).hasDerivAt)).deriv
  have hG_an : AnalyticOnNhd ℂ zetaPoleRemoved univ :=
    fun z _ => zetaPoleRemoved_differentiable.analyticAt z
  have hA_an : AnalyticOnNhd ℂ (zetaEulerApprox2 N) univ :=
    fun z _ => (zetaEulerApprox2_differentiable N).analyticAt z
  have hd2 : deriv (deriv R) 1 =
      deriv (deriv zetaPoleRemoved) 1 - deriv (deriv (zetaEulerApprox2 N)) 1 := by
    rw [show deriv R = fun z => deriv zetaPoleRemoved z - deriv (zetaEulerApprox2 N) z from
      funext h1]
    exact (((hG_an.deriv 1 (mem_univ 1)).differentiableAt.hasDerivAt).sub
      ((hA_an.deriv 1 (mem_univ 1)).differentiableAt.hasDerivAt)).deriv
  rw [← hd2]
  have hinner : ∀ z ∈ sphere (1:ℂ) (1/4), ‖deriv R z‖ ≤ 5/(12*(N:ℝ)^(3/2:ℝ)) := by
    intro z hz
    have hsub : ∀ w ∈ sphere z (1/4), w ∈ closedBall (1:ℂ) (1/2) := by
      intro w hw
      rw [mem_closedBall_iff_norm]
      have ht := norm_add_le (w-z) (z-1)
      rw [sub_add_sub_cancel] at ht
      have h1 := mem_sphere_iff_norm.mp hw
      have h2 := mem_sphere_iff_norm.mp hz
      linarith
    have hc := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
      (by norm_num : (0:ℝ) < 1/4) hR.differentiableOn.diffContOnCl
      (C := 5/(48*(N:ℝ)^(3/2:ℝ)))
      (fun w hw => approx2_error_on_half_disk hN (hsub w hw))
    exact hc.trans_eq (by ring)
  have houter := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0:ℝ) < 1/4) hdR.differentiableOn.diffContOnCl
    (C := 5/(12*(N:ℝ)^(3/2:ℝ))) hinner
  exact houter.trans_eq (by ring)

theorem hasDerivAt_nat_cpow_neg {k : ℕ} (hk : 1 ≤ k) (s : ℂ) :
    HasDerivAt (fun z : ℂ => ((k : ℕ) : ℂ) ^ (-z))
      (-((Real.log (k : ℝ) : ℝ) : ℂ) * ((k : ℕ) : ℂ) ^ (-s)) s := by
  have hkC : ((k : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hkR : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hlog : Complex.log ((k : ℕ) : ℂ) = ((Real.log (k : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hkR]
  have heq : (fun z : ℂ => ((k : ℕ) : ℂ) ^ (-z)) =
      (fun z : ℂ => Complex.exp (((Real.log (k : ℝ) : ℝ) : ℂ) * (-z))) := by
    funext z
    rw [Complex.cpow_def_of_ne_zero hkC, hlog]
  rw [heq]
  have hd := (Complex.hasDerivAt_exp (((Real.log (k : ℝ) : ℝ) : ℂ) * (-s))).comp s
    (((hasDerivAt_id s).neg).const_mul ((Real.log (k : ℝ) : ℝ) : ℂ))
  convert hd using 1
  · rfl
  · rw [Complex.cpow_def_of_ne_zero hkC, hlog]
    ring

theorem hasDerivAt_nat_cpow_one_sub {k : ℕ} (hk : 1 ≤ k) (s : ℂ) :
    HasDerivAt (fun z : ℂ => ((k : ℕ) : ℂ) ^ ((1 : ℂ) - z))
      (-((Real.log (k : ℝ) : ℝ) : ℂ) * ((k : ℕ) : ℂ) ^ ((1 : ℂ) - s)) s := by
  have h := (hasDerivAt_nat_cpow_neg hk (s - 1)).comp s ((hasDerivAt_id s).sub_const 1)
  simp only [id_eq] at h
  convert h using 1
  · funext z
    congr 1
    ring
  · have he : -(s - 1) = (1 : ℂ) - s := by ring
    rw [he]
    ring

def zetaEulerApprox2DerivFormula (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-s)) -
    (s - 1) * (∑ n ∈ Finset.range N, ((Real.log (n + 1 : ℝ) : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s)) -
    ((Real.log (N + 1 : ℝ) : ℝ) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ ((1 : ℂ) - s) +
    ((1 / 2 : ℝ) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-s) -
    ((s - 1) / 2) * (((Real.log (N + 1 : ℝ) : ℝ) : ℂ) * ((N + 1 : ℕ) : ℂ) ^ (-s))

private theorem hasDerivAt_dirichlet_sum (N : ℕ) (s : ℂ) :
    HasDerivAt (fun z : ℂ => ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-z))
      (-(∑ n ∈ Finset.range N, ((Real.log (n + 1 : ℝ) : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s))) s := by
  induction N with
  | zero =>
    simpa using hasDerivAt_const s (0 : ℂ)
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    have hterm := hasDerivAt_nat_cpow_neg (by omega : 1 ≤ N + 1) s
    have h := ih.add hterm
    convert h using 1
    push_cast
    ring

private theorem hasDerivAt_weighted_dirichlet_sum (N : ℕ) (s : ℂ) :
    HasDerivAt
      (fun z : ℂ => ∑ n ∈ Finset.range N,
        ((Real.log (n + 1 : ℝ) : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-z))
      (-(∑ n ∈ Finset.range N,
        (((Real.log (n + 1 : ℝ))^2 : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-s))) s := by
  induction N with
  | zero =>
    simpa using hasDerivAt_const s (0 : ℂ)
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    have hterm := (hasDerivAt_nat_cpow_neg (by omega : 1 ≤ N + 1) s).const_mul
      ((Real.log (N + 1 : ℝ) : ℝ) : ℂ)
    have h := ih.add hterm
    convert h using 1
    push_cast
    ring

theorem zetaEulerApprox2_hasDerivAt (N : ℕ) (s : ℂ) :
    HasDerivAt (zetaEulerApprox2 N) (zetaEulerApprox2DerivFormula N s) s := by
  have heq : zetaEulerApprox2 N = fun z : ℂ =>
      (z - 1) * (∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℂ) ^ (-z)) +
        ((N + 1 : ℕ) : ℂ) ^ ((1 : ℂ) - z) + ((z - 1) / 2) * ((N + 1 : ℕ) : ℂ) ^ (-z) := by
    funext z
    simpa only [Nat.cast_add, Nat.cast_one] using zetaEulerCell2_partial_sum N z
  rw [heq]
  have hd1 := ((hasDerivAt_id s).sub_const 1).mul (hasDerivAt_dirichlet_sum N s)
  have hd2 := hasDerivAt_nat_cpow_one_sub (by omega : 1 ≤ N + 1) s
  have hd3 := (((hasDerivAt_id s).sub_const 1).div_const 2).mul
    (hasDerivAt_nat_cpow_neg (by omega : 1 ≤ N + 1) s)
  have h := (hd1.add hd2).add hd3
  simp only [id_eq] at h
  convert h using 1
  unfold zetaEulerApprox2DerivFormula
  push_cast
  ring

theorem zetaEulerApprox2_deriv_eq (N : ℕ) (s : ℂ) :
    deriv (zetaEulerApprox2 N) s = zetaEulerApprox2DerivFormula N s :=
  (zetaEulerApprox2_hasDerivAt N s).deriv

private theorem inv_nat_sub_one_tendsto_zero (C : ℝ) :
    Tendsto (fun M : ℕ => C * (((M - 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) := by
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hsub : Tendsto (fun M : ℕ => ((M - 1 : ℕ) : ℝ)) atTop atTop :=
    hcast.comp (tendsto_sub_atTop_nat 1)
  have hi : Tendsto (fun M : ℕ => (((M - 1 : ℕ) : ℝ)⁻¹)) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hsub
  simpa only [mul_zero] using hi.const_mul C

private theorem rpow_three_halves_ge_self {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ≤ (k : ℝ) ^ (3 / 2 : ℝ) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hkR (by norm_num : (1 : ℝ) ≤ 3 / 2)


/-- Classical Stieltjes sequence `gamma_{1,M} = sum_{k=1}^M (log k)/k - (log M)^2 / 2`. -/
def stieltjesGamma1Seq (M : ℕ) : ℝ :=
  (∑ n ∈ Finset.range M, Real.log (n + 1 : ℝ) / (n + 1 : ℝ)) - (Real.log (M : ℝ))^2 / 2

/-- Trapezoidal Stieltjes approximant `gamma_1^mid(M) = gamma_{1,M} - (log M)/(2M)`. -/
def stieltjesGamma1Mid (M : ℕ) : ℝ :=
  stieltjesGamma1Seq M - Real.log (M : ℝ) / (2 * (M : ℝ))

/-- First Stieltjes constant `gamma_1 = -Re(G''(1)) / 2`. -/
def stieltjesGamma1 : ℝ :=
  -(deriv (deriv zetaPoleRemoved) 1).re / 2

/-- Exact closed-form evaluation `G_N''(1) = -2 * stieltjesGamma1Mid (N + 1)`. -/
theorem zetaEulerApprox2_second_deriv_one (N : ℕ) :
    deriv (deriv (zetaEulerApprox2 N)) 1 = ((-2 * stieltjesGamma1Mid (N + 1) : ℝ) : ℂ) := by
  rw [show deriv (zetaEulerApprox2 N) = zetaEulerApprox2DerivFormula N from
    funext (zetaEulerApprox2_deriv_eq N)]
  have hd1 := hasDerivAt_dirichlet_sum N 1
  have hd2 := ((hasDerivAt_id (1 : ℂ)).sub_const 1).mul (hasDerivAt_weighted_dirichlet_sum N 1)
  have hd3 := (hasDerivAt_nat_cpow_one_sub (by omega : 1 ≤ N + 1) 1).const_mul
    ((Real.log (N + 1 : ℝ) : ℝ) : ℂ)
  have hd4 := (hasDerivAt_nat_cpow_neg (by omega : 1 ≤ N + 1) 1).const_mul ((1 / 2 : ℝ) : ℂ)
  have hd5 := (((hasDerivAt_id (1 : ℂ)).sub_const 1).div_const 2).mul
    ((hasDerivAt_nat_cpow_neg (by omega : 1 ≤ N + 1) 1).const_mul ((Real.log (N + 1 : ℝ) : ℝ) : ℂ))
  have hd := (((hd1.sub hd2).sub hd3).add hd4).sub hd5
  simp only [id_eq] at hd
  have hderiv (f : ℂ → ℂ) (d : ℂ) (h : HasDerivAt f d 1)
      (hf : f = zetaEulerApprox2DerivFormula N) : deriv (zetaEulerApprox2DerivFormula N) 1 = d := by
    rw [← hf]
    exact h.deriv
  rw [hderiv _ _ hd (by funext z; rfl)]
  simp only [sub_self, zero_mul, add_zero, sub_zero, one_mul, Complex.cpow_zero]
  have hsum_cast : (∑ n ∈ Finset.range N,
      ((Real.log (n + 1 : ℝ) : ℝ) : ℂ) * ((n + 1 : ℕ) : ℂ) ^ (-(1 : ℂ))) =
      ((∑ n ∈ Finset.range N, Real.log (n + 1 : ℝ) / (n + 1 : ℝ) : ℝ) : ℂ) := by
    push_cast
    apply Finset.sum_congr rfl
    intro n hn
    rw [Complex.cpow_neg, Complex.cpow_one, div_eq_mul_inv]

  rw [hsum_cast, Complex.cpow_neg, Complex.cpow_one]
  unfold stieltjesGamma1Mid stieltjesGamma1Seq
  rw [Finset.sum_range_succ]
  have hN1 : ((N + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show N + 1 ≠ 0 by omega)
  have hN1R : ((N : ℝ) + 1) ≠ 0 := by positivity
  push_cast at hN1 ⊢
  field_simp [hN1, hN1R]
  ring

theorem zetaPoleRemoved_second_deriv_one :
    deriv (deriv zetaPoleRemoved) 1 = ((-2 * stieltjesGamma1 : ℝ) : ℂ) := by
  have him_lim : Tendsto (fun _ : ℕ => |(deriv (deriv zetaPoleRemoved) 1).im|) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _
      (inv_nat_sub_one_tendsto_zero (5 / 3))
    filter_upwards [eventually_ge_atTop 2] with M hM
    have hM1 : 1 ≤ M - 1 := by omega
    have herr := zetaPoleRemoved_second_deriv_one_approx2_error hM1
    have him_le := Complex.abs_im_le_norm
      (deriv (deriv zetaPoleRemoved) 1 - deriv (deriv (zetaEulerApprox2 (M - 1))) 1)
    rw [zetaEulerApprox2_second_deriv_one] at herr
    rw [Complex.sub_im, zetaEulerApprox2_second_deriv_one, Complex.ofReal_im, sub_zero] at him_le
    change |(deriv (deriv zetaPoleRemoved) 1).im| ≤ ‖deriv (deriv zetaPoleRemoved) 1 -
      ((-2 * stieltjesGamma1Mid (M - 1 + 1) : ℝ) : ℂ)‖ at him_le
    have hrp := rpow_three_halves_ge_self hM1
    have hk_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast hM1
    exact (him_le.trans herr).trans ((div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by linarith : 3 * ((M - 1 : ℕ) : ℝ) ≤ 3 * ((M - 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))).trans_eq (by ring))
  have him_abs0 : |(deriv (deriv zetaPoleRemoved) 1).im| = 0 :=
    tendsto_nhds_unique tendsto_const_nhds him_lim
  have him_zero : (deriv (deriv zetaPoleRemoved) 1).im = 0 := by
    have hle : |(deriv (deriv zetaPoleRemoved) 1).im| ≤ 0 := by linarith [him_abs0]
    have hbd := abs_le.mp hle
    linarith
  apply Complex.ext
  · simp only [stieltjesGamma1, Complex.ofReal_re]
    ring
  · simp [him_zero]

/-- Explicit `O(N^(-3/2))` error bound for the trapezoidal Stieltjes approximant. -/
theorem stieltjesGamma1_mid_error {N : ℕ} (hN : 1 ≤ N) :
    |stieltjesGamma1 - stieltjesGamma1Mid (N + 1)| ≤ 5 / (6 * (N : ℝ) ^ (3 / 2 : ℝ)) := by
  have h := zetaPoleRemoved_second_deriv_one_approx2_error hN
  rw [zetaPoleRemoved_second_deriv_one, zetaEulerApprox2_second_deriv_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    show -2 * stieltjesGamma1 - -2 * stieltjesGamma1Mid (N + 1) =
      (-2 : ℝ) * (stieltjesGamma1 - stieltjesGamma1Mid (N + 1)) by ring,
    abs_mul, show |(-2 : ℝ)| = 2 by norm_num] at h
  have hid : 5 / (3 * (N : ℝ) ^ (3 / 2 : ℝ)) =
      2 * (5 / (6 * (N : ℝ) ^ (3 / 2 : ℝ))) := by ring
  rw [hid] at h
  linarith only [h]

theorem tendsto_stieltjesGamma1Mid :
    Tendsto stieltjesGamma1Mid atTop (𝓝 stieltjesGamma1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [Real.norm_eq_abs]
  apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _
    (inv_nat_sub_one_tendsto_zero (5 / 6))
  filter_upwards [eventually_ge_atTop 2] with M hM
  have hM1 : 1 ≤ M - 1 := by omega
  have herr := stieltjesGamma1_mid_error hM1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ M), abs_sub_comm] at herr
  have hrp := rpow_three_halves_ge_self hM1
  have hk_pos : (0 : ℝ) < ((M - 1 : ℕ) : ℝ) := by exact_mod_cast hM1
  exact herr.trans ((div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (by linarith : 6 * ((M - 1 : ℕ) : ℝ) ≤ 6 * ((M - 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))).trans_eq (by ring))

/-- Convergence of the classical textbook Stieltjes limit `lim_{M -> infty} gamma_{1,M} = gamma_1`. -/
theorem tendsto_stieltjesGamma1Seq :
    Tendsto stieltjesGamma1Seq atTop (𝓝 stieltjesGamma1) := by
  have hlog_div : Tendsto (fun M : ℕ => Real.log (M : ℝ) / (2 * (M : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      simpa only [Real.rpow_one] using
        (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun M : ℕ => (1 / 2 : ℝ) * (Real.log (M : ℝ) / (M : ℝ))) atTop (𝓝 0) := by
      simpa using (h1.comp tendsto_natCast_atTop_atTop).const_mul (1 / 2 : ℝ)
    apply h2.congr'
    filter_upwards [eventually_ge_atTop 1] with M _
    ring
  have h := tendsto_stieltjesGamma1Mid.add hlog_div
  simpa only [stieltjesGamma1Mid, sub_add_cancel, add_zero] using h

end
end JacobsthalFormal

end

section

/-! Fixed-point logarithm certificates from EulerCellRH. The evaluator uses
integer intervals and the soundness proof encloses the Mathlib real logarithm. -/
set_option autoImplicit false
set_option maxRecDepth 200000
set_option maxHeartbeats 3200000

namespace JacobsthalLean

/-- Fixed-point scale `S = 10^18`. -/
def ivScale : Nat := 1000000000000000000

/-- Closed non-negative interval `[lo / ivScale, hi / ivScale]`. -/
structure NIV where
  lo : Nat
  hi : Nat
  deriving Repr, DecidableEq, Inhabited

namespace NIV

def mkChecked (lo hi : Nat) : Option NIV :=
  if lo <= hi then some ⟨lo, hi⟩ else none

def ofNat (n : Nat) : NIV :=
  ⟨ivScale * n, ivScale * n⟩

def frac (num den : Nat) : Option NIV :=
  if den == 0 then none
  else mkChecked ((ivScale * num) / den) ((ivScale * num + den - 1) / den)

def add (a b : NIV) : NIV :=
  ⟨a.lo + b.lo, a.hi + b.hi⟩

def subChecked (a b : NIV) : Option NIV :=
  if b.hi <= a.lo then
    mkChecked (a.lo - b.hi) (a.hi - b.lo)
  else
    none

def mul (a b : NIV) : NIV :=
  ⟨(a.lo * b.lo) / ivScale, (ivScale + a.hi * b.hi - 1) / ivScale⟩

def divChecked (a b : NIV) : Option NIV :=
  if b.lo == 0 then none
  else mkChecked ((ivScale * a.lo) / b.hi) ((ivScale * a.hi + b.lo - 1) / b.lo)


-- Keep the interval operations abstract while proving the recursion equations.
private def artanhLoopWith (mul : NIV → NIV → NIV) (divide : NIV → NIV → Option NIV)
    (natIv : Nat → NIV) (add : NIV → NIV → NIV) (w2 : NIV) :
    Nat → Nat → NIV → NIV → Option NIV
  | 0, _, _, ser => some ser
  | fuel + 1, k, pwr, ser =>
    let nextPwr := mul pwr w2
    (divide nextPwr (natIv (2 * k + 1))).bind fun term =>
      artanhLoopWith mul divide natIv add w2 fuel (k + 1) nextPwr (add ser term)

def artanhLoop (w2 : NIV) (k fuel : Nat) (pwr ser : NIV) : Option NIV :=
  artanhLoopWith mul divChecked ofNat add w2 fuel k pwr ser

private theorem artanhLoopWith_succ (mul : NIV → NIV → NIV) (divide : NIV → NIV → Option NIV)
    (natIv : Nat → NIV) (add : NIV → NIV → NIV) (w2 : NIV) (k fuel : Nat) (pwr ser : NIV) :
    artanhLoopWith mul divide natIv add w2 (fuel + 1) k pwr ser =
      (divide (mul pwr w2) (natIv (2 * k + 1))).bind (fun term =>
        artanhLoopWith mul divide natIv add w2 fuel (k + 1) (mul pwr w2) (add ser term)) := rfl

theorem artanhLoop_zero (w2 pwr ser : NIV) (k : Nat) : artanhLoop w2 k 0 pwr ser = some ser := rfl

theorem artanhLoop_succ (w2 pwr ser : NIV) (k fuel : Nat) :
    artanhLoop w2 k (fuel + 1) pwr ser =
      (divChecked (mul pwr w2) (ofNat (2 * k + 1))).bind (fun term =>
        artanhLoop w2 (k + 1) fuel (mul pwr w2) (add ser term)) :=
  artanhLoopWith_succ mul divChecked ofNat add w2 k fuel pwr ser

/-- Pointwise preservation of the original Lean 4.15 evaluator. -/
theorem frac_eq_original (num den : Nat) :
    frac num den = (
  if den == 0 then none
  else mkChecked ((num * ivScale) / den) ((num * ivScale + den - 1) / den)
    ) := by
  simp only [frac, Nat.mul_comm, Nat.add_comm]


/-- Pointwise preservation of the original Lean 4.15 evaluator. -/
theorem mul_eq_original (a b : NIV) :
    mul a b = (
  ⟨(a.lo * b.lo) / ivScale, (a.hi * b.hi + ivScale - 1) / ivScale⟩
    ) := by
  simp only [mul, Nat.mul_comm, Nat.add_comm]


/-- Pointwise preservation of the original Lean 4.15 evaluator. -/
theorem divChecked_eq_original (a b : NIV) :
    divChecked a b = (
  if b.lo == 0 then none
  else mkChecked ((a.lo * ivScale) / b.hi) ((a.hi * ivScale + b.lo - 1) / b.lo)
    ) := by
  simp only [divChecked, Nat.mul_comm, Nat.add_comm]

end NIV
end JacobsthalLean

namespace JacobsthalFormal
open JacobsthalLean
open scoped BigOperators

def logSmallRatio (a : NIV) : Option NIV := do
  if a.lo < ivScale ∨ 32 * ivScale < 25 * a.hi then none else do
  let num ← NIV.subChecked a (NIV.ofNat 1)
  let w ← NIV.divChecked num (NIV.add a (NIV.ofNat 1))
  let ser ← NIV.artanhLoop (NIV.mul w w) 1 9 w w
  pure ⟨2 * ser.lo, 2 * ser.hi + 1⟩


def sharpLogFiveFourths : NIV := ⟨223143551314209748, 223143551314209769⟩
def sharpLogThirtyTwoTwentyFifths : NIV := ⟨246860077931525790, 246860077931525811⟩
def sharpLogEightFifths : NIV := NIV.add sharpLogFiveFourths sharpLogThirtyTwoTwentyFifths
def sharpLogTwo : NIV := NIV.add sharpLogEightFifths sharpLogFiveFourths

def findLog2Shift (n : Nat) : Nat → Nat → Nat
  | 0, e => e
  | fuel + 1, e => if n ≤ 2 * (2 ^ e) then e else findLog2Shift n fuel (e + 1)

def sharpLogPosNat (n : ℕ) : Option NIV := do
  let e := findLog2Shift n 24 0
  let p2 := 2 ^ e
  if n < p2 ∨ 2 * p2 < n then none else
  if 4 * n ≤ 5 * p2 then do
    let r ← NIV.frac n p2
    let lr ← logSmallRatio r
    pure (NIV.add (NIV.mul (NIV.ofNat e) sharpLogTwo) lr)
  else if 5 * n ≤ 8 * p2 then do
    let r ← NIV.frac (4 * n) (5 * p2)
    let lr ← logSmallRatio r
    pure (NIV.add (NIV.add (NIV.mul (NIV.ofNat e) sharpLogTwo) sharpLogFiveFourths) lr)
  else do
    let r ← NIV.frac (5 * n) (8 * p2)
    let lr ← logSmallRatio r
    pure (NIV.add (NIV.add (NIV.mul (NIV.ofNat e) sharpLogTwo) sharpLogEightFifths) lr)

set_option maxHeartbeats 16000000 in
theorem sharpLogFiveFourths_checked :
    (NIV.frac 5 4 >>= logSmallRatio) = some sharpLogFiveFourths := by decide +kernel

set_option maxHeartbeats 16000000 in
theorem sharpLogThirtyTwoTwentyFifths_checked :
    (NIV.frac 32 25 >>= logSmallRatio) = some sharpLogThirtyTwoTwentyFifths := by decide +kernel

noncomputable section

/-- Mathematical meaning of the existing executable fixed-point intervals. -/
def Encloses (a : NIV) (x : ℝ) : Prop :=
  (a.lo : ℝ) ≤ x * (ivScale : ℝ) ∧ x * (ivScale : ℝ) ≤ (a.hi : ℝ)

theorem scale_pos : (0 : ℝ) < ivScale := by norm_num [ivScale]

theorem Encloses.nonneg {a : NIV} {x : ℝ} (h : Encloses a x) : 0 ≤ x := by
  have hl : (0 : ℝ) ≤ a.lo := Nat.cast_nonneg _
  have hp := scale_pos
  dsimp [Encloses] at h
  nlinarith

theorem Encloses.ordered {a : NIV} {x : ℝ} (h : Encloses a x) : a.lo ≤ a.hi := by
  have hh := h.1.trans h.2
  exact_mod_cast hh

theorem mkChecked_values {lo hi : ℕ} {c : NIV} (h : NIV.mkChecked lo hi = some c) :
    c.lo = lo ∧ c.hi = hi := by
  unfold NIV.mkChecked at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · contradiction

theorem floor_ceil_scaled (n d : ℕ) (hd : 0 < d) :
    ((n / d : ℕ) : ℝ) * d ≤ n ∧
      (n : ℝ) ≤ (((n + d - 1) / d : ℕ) : ℝ) * d := by
  constructor
  · exact_mod_cast Nat.div_mul_le_self n d
  · have hr := Nat.mod_lt (n + d - 1) hd
    have he : (n + d - 1) / d * d + (n + d - 1) % d = n + d - 1 := by
      simpa only [Nat.mul_comm] using Nat.div_add_mod (n + d - 1) d
    have hh : n ≤ (n + d - 1) / d * d := by omega
    exact_mod_cast hh

theorem encloses_ofNat (n : ℕ) : Encloses (NIV.ofNat n) n := by
  simp [Encloses, NIV.ofNat, mul_comm]

theorem encloses_add {a b : NIV} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (NIV.add a b) (x + y) := by
  dsimp [Encloses, NIV.add] at *
  push_cast
  constructor <;> nlinarith [ha.1, ha.2, hb.1, hb.2]

theorem encloses_mul {a b : NIV} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y) :
    Encloses (NIV.mul a b) (x * y) := by
  rw [NIV.mul_eq_original]
  have hp := scale_pos
  have hn : 0 < ivScale := by decide
  have hlo := (floor_ceil_scaled (a.lo * b.lo) ivScale hn).1
  have hhi := (floor_ceil_scaled (a.hi * b.hi) ivScale hn).2
  have hxylo := mul_le_mul ha.1 hb.1 (Nat.cast_nonneg b.lo)
    (mul_nonneg ha.nonneg hp.le)
  have hxyhi := mul_le_mul ha.2 hb.2 (mul_nonneg hb.nonneg hp.le) (Nat.cast_nonneg a.hi)
  push_cast at hlo hhi
  constructor
  · change (((a.lo * b.lo) / ivScale : ℕ) : ℝ) ≤ (x * y) * ivScale
    nlinarith
  · change (x * y) * ivScale ≤ (((a.hi * b.hi + ivScale - 1) / ivScale : ℕ) : ℝ)
    nlinarith

theorem encloses_sub {a b c : NIV} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y)
    (hc : NIV.subChecked a b = some c) : Encloses c (x - y) := by
  unfold NIV.subChecked at hc
  split at hc
  next hguard =>
    obtain ⟨hlo, hhi⟩ := mkChecked_values hc
    have hguard2 : b.lo ≤ a.hi := le_trans hb.ordered (le_trans hguard ha.ordered)
    constructor
    · rw [hlo, Nat.cast_sub hguard]
      nlinarith [ha.1, hb.2]
    · rw [hhi, Nat.cast_sub hguard2]
      nlinarith [ha.2, hb.1]
  next => contradiction

theorem encloses_div {a b c : NIV} {x y : ℝ} (ha : Encloses a x) (hb : Encloses b y)
    (hc : NIV.divChecked a b = some c) : Encloses c (x / y) := by
  rw [NIV.divChecked_eq_original] at hc
  split at hc
  next => contradiction
  next hguard =>
    have hb0 : 0 < b.lo := Nat.pos_of_ne_zero (by simpa using hguard)
    have hbh : 0 < b.hi := lt_of_lt_of_le hb0 hb.ordered
    have hy : 0 < y := by
      have hlo : (0 : ℝ) < b.lo := by exact_mod_cast hb0
      have hp := scale_pos
      nlinarith [hb.1]
    obtain ⟨hcl, hch⟩ := mkChecked_values hc
    have hlo := (floor_ceil_scaled (a.lo * ivScale) b.hi hbh).1
    have hhi := (floor_ceil_scaled (a.hi * ivScale) b.lo hb0).2
    have hmullo := mul_le_mul_of_nonneg_left hb.2 (Nat.cast_nonneg c.lo)
    have hmulhi := mul_le_mul_of_nonneg_left hb.1 (Nat.cast_nonneg c.hi)
    push_cast at hlo hhi
    rw [← hcl] at hlo
    rw [← hch] at hhi
    have hp := scale_pos
    have hxl : (c.lo : ℝ) * y ≤ x * ivScale := by nlinarith [ha.1]
    have hxh : x * ivScale ≤ (c.hi : ℝ) * y := by nlinarith [ha.2]
    constructor
    · change (c.lo : ℝ) ≤ x / y * ivScale
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hy).mpr hxl
    · change x / y * ivScale ≤ (c.hi : ℝ)
      rw [div_mul_eq_mul_div]
      exact (div_le_iff₀ hy).mpr hxh

theorem encloses_frac {n d : ℕ} {c : NIV} (hc : NIV.frac n d = some c) :
    Encloses c ((n : ℝ) / d) := by
  rw [NIV.frac_eq_original] at hc
  split at hc
  next => contradiction
  next hd =>
    have hd0 : 0 < d := Nat.pos_of_ne_zero (by simpa using hd)
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
    obtain ⟨hlo, hhi⟩ := mkChecked_values hc
    have hb := floor_ceil_scaled (n * ivScale) d hd0
    push_cast at hb
    constructor
    · change (c.lo : ℝ) ≤ (n : ℝ) / d * ivScale
      rw [hlo, div_mul_eq_mul_div]
      exact (le_div_iff₀ hdR).mpr hb.1
    · change (n : ℝ) / d * ivScale ≤ (c.hi : ℝ)
      rw [hhi, div_mul_eq_mul_div]
      exact (div_le_iff₀ hdR).mpr hb.2

def oddLogSum (w : ℝ) (k : ℕ) : ℝ := ∑ i ∈ Finset.range k, w^(2*i+1)/(2*i+1)

/-- Exact cancellation of the even powers in the two degree-20 log polynomials. -/
theorem log_polynomial_difference (w : ℝ) :
    (∑ i ∈ Finset.range 20, w^(i+1)/(i+1)) -
    (∑ i ∈ Finset.range 20, (-w)^(i+1)/(i+1)) = 2*oddLogSum w 10 := by
  norm_num [oddLogSum, Finset.sum_range_succ]
  ring

theorem log_from_ratio {y : ℝ} (hy : 1 ≤ y) :
    Real.log (1+(y-1)/(y+1))-Real.log (1-(y-1)/(y+1)) = Real.log y := by
  have hy0 : 0 < y := by linarith
  have hd : y+1 ≠ 0 := by linarith
  have hm : 1-(y-1)/(y+1) ≠ 0 := by
    rw [show 1-(y-1)/(y+1) = 2/(y+1) by field_simp [hd] <;> ring]
    exact div_ne_zero (by norm_num) hd
  have hp : 1+(y-1)/(y+1) ≠ 0 := by
    rw [show 1+(y-1)/(y+1) = (2*y)/(y+1) by field_simp [hd] <;> ring]
    exact div_ne_zero (mul_ne_zero (by norm_num) hy0.ne') hd
  rw [← Real.log_div hp hm]
  congr 1
  field_simp
  ring

theorem oddLogSum_succ (w : ℝ) (k : ℕ) :
    oddLogSum w (k+1) = oddLogSum w k + w^(2*k+1)/(2*k+1) :=
  Finset.sum_range_succ _ _


theorem encloses_artanhLoop {w2 pwr ser c : NIV} {w : ℝ} {k : ℕ}
    (hw2 : Encloses w2 (w*w)) (hp : Encloses pwr (w^(2*k+1)))
    (hs : Encloses ser (oddLogSum w (k+1))) (fuel : ℕ)
    (hc : NIV.artanhLoop w2 (k+1) fuel pwr ser = some c) :
    Encloses c (oddLogSum w (k+fuel+1)) := by
  induction fuel generalizing k pwr ser c with
  | zero =>
    have hsc : ser = c := Option.some.inj
      ((NIV.artanhLoop_zero w2 pwr ser (k+1)).symm.trans hc)
    subst c
    simpa only [Nat.add_zero] using hs
  | succ fuel ih =>
    have hstep := (NIV.artanhLoop_succ w2 pwr ser (k+1) fuel).symm.trans hc
    have hpnext : Encloses (NIV.mul pwr w2) (w^(2*(k+1)+1)) := by
      have he : w^(2*k+1)*(w*w) = w^(2*(k+1)+1) := by
        rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, pow_add]
        ring
      rw [← he]
      exact encloses_mul hp hw2
    cases ht : NIV.divChecked (NIV.mul pwr w2) (NIV.ofNat (2*(k+1)+1)) with
    | none => simp only [ht, Option.bind_none, reduceCtorEq] at hstep
    | some term =>
      have hterm := encloses_div hpnext (encloses_ofNat (2*(k+1)+1)) ht
      have hsum : Encloses (NIV.add ser term) (oddLogSum w (k+1+1)) := by
        rw [oddLogSum_succ]
        simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] using encloses_add hs hterm
      have hcnext : NIV.artanhLoop w2 (k+1+1) fuel (NIV.mul pwr w2) (NIV.add ser term) = some c := by
        simpa only [ht, Option.bind_some] using hstep
      have h := ih hpnext hsum hcnext
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

theorem oddLogSum_bounds_eighth {w : ℝ} (hw : 0 ≤ w) (hw8 : w ≤ 1/8) :
    2 * oddLogSum w 10 ≤ Real.log (1 + w) - Real.log (1 - w) ∧
      Real.log (1 + w) - Real.log (1 - w) ≤ 2 * oddLogSum w 10 + 1 / (ivScale : ℝ) := by
  have hw1 : |w| < 1 := by rw [abs_of_nonneg hw]; linarith
  have hn1 : |-w| < 1 := by simpa using hw1
  have hspos := Real.hasSum_pow_div_log_of_abs_lt_one hw1
  have hsneg := Real.hasSum_pow_div_log_of_abs_lt_one hn1
  have hs : HasSum (fun i : ℕ => w^(i + 1) / (i + 1) - (-w)^(i + 1) / (i + 1))
      (Real.log (1 + w) - Real.log (1 - w)) := by
    convert hspos.sub hsneg using 1 <;> simp <;> ring
  have hnonneg (i : ℕ) : 0 ≤ w^(i + 1) / (i + 1) - (-w)^(i + 1) / (i + 1) := by
    have hp : (-w)^(i + 1) ≤ w^(i + 1) := by
      calc
        (-w)^(i + 1) ≤ |(-w)^(i + 1)| := le_abs_self _
        _ = w^(i + 1) := by simp [abs_of_nonneg hw]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right hp (by positivity))
  have hlo := hs.summable.sum_le_tsum (Finset.range 20) (fun i _ => hnonneg i)
  rw [hs.tsum_eq, Finset.sum_sub_distrib, log_polynomial_difference] at hlo
  refine ⟨hlo, ?_⟩
  have hp := Real.abs_log_sub_add_sum_range_le hw1 20
  have hn := Real.abs_log_sub_add_sum_range_le hn1 20
  simp only [abs_of_nonneg hw, abs_neg, sub_neg_eq_add] at hp hn
  have he := log_polynomial_difference w
  have hr : 2 * w^21 / (1 - w) ≤ 1 / (ivScale : ℝ) := by
    calc
      2 * w^21 / (1 - w) ≤ 2 * (1/8 : ℝ)^21 / (1 - 1/8) := by gcongr
      _ ≤ 1 / (ivScale : ℝ) := by norm_num [ivScale]
  have hp' := (abs_le.mp hp).1
  have hn' := (abs_le.mp hn).2
  have hr' : 2 * (w^21 / (1 - w)) ≤ 1 / (ivScale : ℝ) := by simpa only [mul_div_assoc] using hr
  norm_num only at hp' hn'
  linarith only [he, hp', hn', hr']

theorem encloses_logSmallRatio {a out : NIV} {y : ℝ} (ha : Encloses a y)
    (he : logSmallRatio a = some out) : Encloses out (Real.log y) := by
  unfold logSmallRatio at he
  split at he
  next => contradiction
  next h =>
    have hlo : ivScale ≤ a.lo := by omega
    have hhi : 25 * a.hi ≤ 32 * ivScale := by omega
    have hy : 1 ≤ y ∧ 25 * y ≤ 32 := by
      have hl : (ivScale : ℝ) ≤ a.lo := by exact_mod_cast hlo
      have hh : 25 * (a.hi : ℝ) ≤ 32 * (ivScale : ℝ) := by exact_mod_cast hhi
      have hS := scale_pos
      constructor <;> nlinarith [ha.1, ha.2]
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨num, hn, w, hw, ser, hs, ho⟩ := he
    cases Option.some.inj ho
    have hn' := encloses_sub ha (show Encloses (NIV.ofNat 1) (1 : ℝ) by simpa using encloses_ofNat 1) hn
    have hd' := encloses_add ha (show Encloses (NIV.ofNat 1) (1 : ℝ) by simpa using encloses_ofNat 1)
    have hw' := encloses_div hn' hd' hw
    have hp : Encloses w (((y - 1) / (y + 1))^(2 * 0 + 1)) := by simpa using hw'
    have hz : Encloses w (oddLogSum ((y - 1) / (y + 1)) (0 + 1)) := by simpa [oddLogSum] using hw'
    have hser := encloses_artanhLoop (encloses_mul hw' hw') hp hz 9 hs
    have hw8 : (y - 1) / (y + 1) ≤ 1 / 8 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hb := oddLogSum_bounds_eighth hw'.nonneg hw8
    rw [log_from_ratio hy.1] at hb
    have hS := scale_pos
    have hpad : (1 / (ivScale : ℝ)) * (ivScale : ℝ) = 1 := by field_simp [hS.ne']
    dsimp [Encloses] at hser ⊢
    push_cast
    constructor <;> nlinarith [hser.1, hser.2, hb.1, hb.2, hpad]

theorem sharpLogFiveFourths_sound : Encloses sharpLogFiveFourths (Real.log (5 / 4 : ℝ)) := by
  have hc := sharpLogFiveFourths_checked
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨r, hr, hl⟩ := hc
  simpa only [Nat.cast_ofNat] using encloses_logSmallRatio (encloses_frac hr) hl

theorem sharpLogThirtyTwoTwentyFifths_sound :
    Encloses sharpLogThirtyTwoTwentyFifths (Real.log (32 / 25 : ℝ)) := by
  have hc := sharpLogThirtyTwoTwentyFifths_checked
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hc
  obtain ⟨r, hr, hl⟩ := hc
  simpa only [Nat.cast_ofNat] using encloses_logSmallRatio (encloses_frac hr) hl

theorem sharpLogEightFifths_sound : Encloses sharpLogEightFifths (Real.log (8 / 5 : ℝ)) := by
  have h := encloses_add sharpLogFiveFourths_sound sharpLogThirtyTwoTwentyFifths_sound
  have hl : Real.log (5 / 4 : ℝ) + Real.log (32 / 25 : ℝ) = Real.log (8 / 5 : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rwa [hl] at h

theorem sharpLogTwo_sound : Encloses sharpLogTwo (Real.log 2) := by
  have h := encloses_add sharpLogEightFifths_sound sharpLogFiveFourths_sound
  have hl : Real.log (8 / 5 : ℝ) + Real.log (5 / 4 : ℝ) = Real.log 2 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rwa [hl] at h

theorem encloses_sharpLogPosNat {n : ℕ} {out : NIV}
    (he : sharpLogPosNat n = some out) : Encloses out (Real.log (n : ℝ)) := by
  unfold sharpLogPosNat at he
  dsimp only at he
  let e := findLog2Shift n 24 0
  let p2 := 2 ^ e
  change (if n < p2 ∨ 2 * p2 < n then none else _) = some out at he
  split at he
  next => contradiction
  next hbd =>
    have hp2_pos : 0 < p2 := Nat.pos_of_ne_zero (by positivity)
    have hn_lo : p2 ≤ n := by omega
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le hp2_pos hn_lo)
    have hp2R_pos : (0 : ℝ) < p2 := by exact_mod_cast hp2_pos
    have hp2_cast : (p2 : ℝ) = (2 : ℝ) ^ e := by dsimp [p2]; push_cast; rfl
    have hbase : Encloses (NIV.mul (NIV.ofNat e) sharpLogTwo) ((e : ℝ) * Real.log 2) :=
      encloses_mul (encloses_ofNat e) sharpLogTwo_sound
    have hlog_p2 : Real.log (p2 : ℝ) = (e : ℝ) * Real.log 2 := by
      rw [hp2_cast, Real.log_pow]
    split at he
    · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
      obtain ⟨r, hr, lr, hlr, ho⟩ := he
      cases Option.some.inj ho
      have hlr' := encloses_logSmallRatio (encloses_frac hr) hlr
      have htot := encloses_add hbase hlr'
      have hid : (e : ℝ) * Real.log 2 + Real.log ((n : ℝ) / (p2 : ℝ)) = Real.log (n : ℝ) := by
        rw [← hlog_p2, ← Real.log_mul hp2R_pos.ne' (div_pos hn_pos hp2R_pos).ne',
          mul_div_cancel₀ _ hp2R_pos.ne']
      rwa [hid] at htot
    · split at he
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
        obtain ⟨r, hr, lr, hlr, ho⟩ := he
        cases Option.some.inj ho
        have hlr' := encloses_logSmallRatio (encloses_frac hr) hlr
        have htot := encloses_add (encloses_add hbase sharpLogFiveFourths_sound) hlr'
        push_cast at hlr' htot
        have hid : (e : ℝ) * Real.log 2 + Real.log (5 / 4 : ℝ) +
            Real.log (4 * (n : ℝ) / (5 * (p2 : ℝ))) = Real.log (n : ℝ) := by
          rw [← hlog_p2, ← Real.log_mul hp2R_pos.ne' (by norm_num : (5 / 4 : ℝ) ≠ 0),
            ← Real.log_mul (mul_ne_zero hp2R_pos.ne' (by norm_num))
              (div_pos (by positivity) (by positivity)).ne']
          congr 1
          field_simp [hp2R_pos.ne'] <;> ring
        rw [hp2_cast] at hid
        rwa [hid] at htot
      · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at he
        obtain ⟨r, hr, lr, hlr, ho⟩ := he
        cases Option.some.inj ho
        have hlr' := encloses_logSmallRatio (encloses_frac hr) hlr
        have htot := encloses_add (encloses_add hbase sharpLogEightFifths_sound) hlr'
        push_cast at hlr' htot
        have hid : (e : ℝ) * Real.log 2 + Real.log (8 / 5 : ℝ) +
            Real.log (5 * (n : ℝ) / (8 * (p2 : ℝ))) = Real.log (n : ℝ) := by
          rw [← hlog_p2, ← Real.log_mul hp2R_pos.ne' (by norm_num : (8 / 5 : ℝ) ≠ 0),
            ← Real.log_mul (mul_ne_zero hp2R_pos.ne' (by norm_num))
              (div_pos (by positivity) (by positivity)).ne']
          congr 1
          field_simp [hp2R_pos.ne'] <;> ring
        rw [hp2_cast] at hid
        rwa [hid] at htot


end

/-! The N = 1024 certificate from EulerCellRH's Mod6Wheel modules V227. -/

def stieltjesBlk0_512Iv : NIV := ⟨19391621666877102409, 19391621666877104723⟩
def stieltjesBlk1_513Iv : NIV := ⟨4568360583672536745, 4568360583672537691⟩
def stieltjesSub1025Iv : NIV := ⟨24032798566582386060, 24032798566582390576⟩

def stieltjesBlockEval (start : ℕ) : ℕ → Option NIV
  | 0 => some (NIV.ofNat 0)
  | n + 1 => do
    let a ← stieltjesBlockEval start n
    let l ← sharpLogPosNat (start + n + 1)
    let term ← NIV.divChecked l (NIV.ofNat (start + n + 1))
    pure (NIV.add a term)

def stieltjesSub1025Eval : Option NIV := do
  let l ← sharpLogPosNat 1025
  let sq ← NIV.divChecked (NIV.mul l l) (NIV.ofNat 2)
  let tr ← NIV.divChecked l (NIV.ofNat 2050)
  pure (NIV.add sq tr)


set_option maxHeartbeats 16000000 in

theorem stieltjesBlk0_512_checked : stieltjesBlockEval 0 512 = some stieltjesBlk0_512Iv := by decide +kernel

set_option maxHeartbeats 16000000 in

theorem stieltjesBlk1_513_checked : stieltjesBlockEval 512 513 = some stieltjesBlk1_513Iv := by decide +kernel

theorem stieltjesSub1025_checked : stieltjesSub1025Eval = some stieltjesSub1025Iv := by decide +kernel

noncomputable section

theorem stieltjesBlockEval_sound {start n : ℕ} {v : NIV}
    (he : stieltjesBlockEval start n = some v) :
    Encloses v (∑ k ∈ Finset.range n, Real.log (start + k + 1 : ℝ) / (start + k + 1 : ℝ)) := by
  induction n generalizing v with
  | zero =>
    simp only [stieltjesBlockEval, Option.some.injEq, Finset.range_zero, Finset.sum_empty] at he ⊢
    subst v
    simpa using encloses_ofNat 0
  | succ n ih =>
    simp only [stieltjesBlockEval, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
    obtain ⟨a, ha, l, hl, term, ht, hv⟩ := he
    cases Option.some.inj hv
    have ht' := encloses_div (encloses_sharpLogPosNat hl) (encloses_ofNat (start + n + 1)) ht
    push_cast at ht'
    rw [Finset.sum_range_succ]
    exact encloses_add (ih ha) ht'

end
end JacobsthalFormal

end

section

namespace SharpBounds
def StieltjesGamma1WidthAt (gamma1 : ℝ) (W : ℝ) : Prop :=
  ∃ a b : ℝ, a ≤ gamma1 ∧ gamma1 ≤ b ∧ b - a ≤ W
end SharpBounds

open JacobsthalFormal JacobsthalLean
open scoped BigOperators
set_option autoImplicit false

open Set Filter MeasureTheory intervalIntegral

private noncomputable def logTerm (x : ℝ) : ℝ := Real.log x / x

private noncomputable def logTermSlope (x : ℝ) : ℝ := (1 - Real.log x) / x ^ 2

private noncomputable def logTermCurvature (x : ℝ) : ℝ := (2 * Real.log x - 3) / x ^ 3

private theorem logTerm_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt logTerm (logTermSlope x) x := by
  unfold logTerm logTermSlope
  convert (Real.hasDerivAt_log hx.ne').div (hasDerivAt_id x) hx.ne' using 1
  · rfl
  · simp only [id_eq]
    field_simp [hx.ne']

private theorem logTermSlope_hasDerivAt {x : ℝ} (hx : 0 < x) :
    HasDerivAt logTermSlope (logTermCurvature x) x := by
  unfold logTermSlope logTermCurvature
  convert ((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_log hx.ne')).div
    ((hasDerivAt_id x).pow 2) (pow_ne_zero _ hx.ne') using 1
  · rfl
  · simp only [id_eq, Pi.pow_apply, Pi.sub_apply]
    field_simp [hx.ne'] <;> ring

private theorem logTermCurvature_nonneg {x : ℝ} (hx : 0 < x)
    (hl : (3 / 2 : ℝ) ≤ Real.log x) : 0 ≤ logTermCurvature x := by
  exact div_nonneg (by linarith only [hl]) (by positivity)

/-- On each unit interval the Euler–Maclaurin remainder is the integral of
the curvature against a quadratic kernel lying between zero and one eighth. -/
private theorem trapezoid_error {a : ℝ} (ha : 0 < a)
    (hl : (3 / 2 : ℝ) ≤ Real.log a) :
    let error := (logTerm a + logTerm (a + 1)) / 2 - ∫ x in a..a + 1, logTerm x
    0 ≤ error ∧ error ≤ (logTermSlope (a + 1) - logTermSlope a) / 8 := by
  dsimp only
  let p : ℝ → ℝ := fun x => x - a - 1 / 2
  let q : ℝ → ℝ := fun x => (x - a) * (x - (a + 1)) / 2
  have hab : a ≤ a + 1 := by linarith
  have hpos (x : ℝ) (hx : x ∈ uIcc a (a + 1)) : 0 < x :=
    ha.trans_le ((uIcc_of_le hab ▸ hx).1)
  have hp (x : ℝ) : HasDerivAt p 1 x := by
    simpa [p] using (((hasDerivAt_id x).sub_const a).sub_const (1 / 2 : ℝ))
  have hq (x : ℝ) : HasDerivAt q (p x) x := by
    convert ((((hasDerivAt_id x).sub_const a).mul
      ((hasDerivAt_id x).sub_const (a + 1))).div_const 2) using 1
    · funext t
      rfl
    · simp only [id_eq, p]
      ring
  have hp_cont : Continuous p := (continuous_id.sub continuous_const).sub continuous_const
  have hq_cont : Continuous q :=
    ((continuous_id.sub continuous_const).mul (continuous_id.sub continuous_const)).div_const 2
  have hf' : ContinuousOn logTermSlope (uIcc a (a + 1)) :=
    fun x hx => (logTermSlope_hasDerivAt (hpos x hx)).continuousAt.continuousWithinAt
  have hf'' : ContinuousOn logTermCurvature (uIcc a (a + 1)) := by
    intro x hx
    have hx0 := (hpos x hx).ne'
    have hc : ContinuousAt logTermCurvature x := by
      unfold logTermCurvature
      have hd : ContinuousAt (fun t : ℝ => t ^ (3 : ℕ)) x := continuousAt_id.pow 3
      exact ContinuousAt.div (((Real.continuousAt_log hx0).const_mul 2).sub continuousAt_const)
        hd (pow_ne_zero 3 hx0)
    exact hc.continuousWithinAt
  have hparts₁ := integral_mul_deriv_eq_deriv_mul (a := a) (b := a + 1)
    (fun x _ => hp x) (fun x hx => logTerm_hasDerivAt (hpos x hx))
    (continuous_const.intervalIntegrable _ _) hf'.intervalIntegrable
  rw [show p a = -(1 / 2 : ℝ) by dsimp [p]; ring,
    show p (a + 1) = (1 / 2 : ℝ) by dsimp [p]; ring] at hparts₁
  simp only [one_mul] at hparts₁
  have hparts₂ := integral_mul_deriv_eq_deriv_mul (a := a) (b := a + 1)
    (fun x _ => hq x) (fun x hx => logTermSlope_hasDerivAt (hpos x hx))
    (hp_cont.intervalIntegrable _ _) hf''.intervalIntegrable
  rw [show q a = 0 by simp [q], show q (a + 1) = 0 by simp [q],
    zero_mul, zero_mul, sub_self, zero_sub] at hparts₂
  have hkernel : (∫ x in a..a + 1, -q x * logTermCurvature x) =
      (logTerm a + logTerm (a + 1)) / 2 - ∫ x in a..a + 1, logTerm x := by
    simp_rw [neg_mul, intervalIntegral.integral_neg, hparts₂]
    linarith only [hparts₁]
  have hq_range (x : ℝ) (hx : x ∈ Icc a (a + 1)) : 0 ≤ -q x ∧ -q x ≤ 1 / 8 := by
    dsimp [q]
    constructor
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)]
    · nlinarith only [sq_nonneg (x - a - 1 / 2)]
  have hcurv (x : ℝ) (hx : x ∈ Icc a (a + 1)) : 0 ≤ logTermCurvature x :=
    logTermCurvature_nonneg (ha.trans_le hx.1) (hl.trans (Real.log_le_log ha hx.1))
  rw [← hkernel]
  constructor
  · exact integral_nonneg hab (fun x hx => mul_nonneg (hq_range x hx).1 (hcurv x hx))
  · have h := integral_mono_on (μ := volume) hab ((hq_cont.neg.continuousOn.mul hf'').intervalIntegrable)
      (hf''.intervalIntegrable.const_mul (1 / 8 : ℝ))
      (fun x hx => mul_le_mul_of_nonneg_right (hq_range x hx).2 (hcurv x hx))
    rw [intervalIntegral.integral_const_mul, integral_eq_sub_of_hasDerivAt
      (fun x hx => logTermSlope_hasDerivAt (hpos x hx)) hf''.intervalIntegrable] at h
    exact h.trans_eq (by ring)

private theorem three_halves_le_log {x : ℝ} (hx : 8 ≤ x) : (3 / 2 : ℝ) ≤ Real.log x := by
  apply le_trans _ (Real.log_le_log (by norm_num : (0 : ℝ) < 8) hx)
  rw [show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  linarith only [Real.log_two_gt_d9]

private theorem mid_increment (n : ℕ) (hn : 1025 ≤ n) :
    0 ≤ stieltjesGamma1Mid (n + 1) - stieltjesGamma1Mid n ∧
    stieltjesGamma1Mid (n + 1) - stieltjesGamma1Mid n ≤
      (logTermSlope (↑(n + 1)) - logTermSlope n) / 8 := by
  have hn8 : (8 : ℝ) ≤ n := by exact_mod_cast (show 8 ≤ n by omega)
  have hn0 : (0 : ℝ) < n := by linarith
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpos (x : ℝ) (hx : x ∈ uIcc (n : ℝ) ((n : ℝ) + 1)) : 0 < x :=
    hn0.trans_le ((uIcc_of_le (by linarith : (n : ℝ) ≤ (n : ℝ) + 1) ▸ hx).1)
  have hlog : (∫ x in (n : ℝ)..(n : ℝ) + 1, logTerm x) =
      (Real.log ((n : ℝ) + 1)) ^ 2 / 2 - (Real.log n) ^ 2 / 2 := by
    apply integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => (Real.log t) ^ 2 / 2)
    · intro x hx
      have hx0 := (hpos x hx).ne'
      unfold logTerm
      convert ((Real.hasDerivAt_log hx0).pow 2).div_const 2 using 1
      field_simp [hx0]
      ring
    · exact (show ContinuousOn logTerm (uIcc (n : ℝ) ((n : ℝ) + 1)) from
        fun x hx => (logTerm_hasDerivAt (hpos x hx)).continuousAt.continuousWithinAt).intervalIntegrable
  have hstep : stieltjesGamma1Mid (n + 1) - stieltjesGamma1Mid n =
      (logTerm n + logTerm ((n : ℝ) + 1)) / 2 - ∫ x in (n : ℝ)..(n : ℝ) + 1, logTerm x := by
    rw [hlog]
    unfold stieltjesGamma1Mid stieltjesGamma1Seq logTerm
    rw [Finset.sum_range_succ]
    push_cast
    field_simp [hn0.ne', hn1.ne']
    ring
  rw [hstep, Nat.cast_add, Nat.cast_one]
  exact trapezoid_error hn0 (three_halves_le_log hn8)

/-- Telescope the local Euler–Maclaurin bounds and pass to the same Stieltjes limit. -/
private theorem stieltjes_mid_tail :
    stieltjesGamma1Mid 1025 ≤ stieltjesGamma1 ∧
    stieltjesGamma1 ≤ stieltjesGamma1Mid 1025 + 7 / (8 * (1025 : ℝ) ^ 2) := by
  have hfinite (k : ℕ) : 0 ≤ stieltjesGamma1Mid (1025 + k) - stieltjesGamma1Mid 1025 ∧
      stieltjesGamma1Mid (1025 + k) - stieltjesGamma1Mid 1025 ≤
        (logTermSlope (↑(1025 + k)) - logTermSlope 1025) / 8 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
        have h := mid_increment (1025 + k) (by omega)
        rw [show 1025 + k.succ = (1025 + k) + 1 by omega]
        exact ⟨by linarith only [ih.1, h.1], by linarith only [ih.2, h.2]⟩
  have hlim := tendsto_stieltjesGamma1Mid.comp (tendsto_add_atTop_nat 1025)
  simp only [Function.comp_def, Nat.add_comm _ 1025] at hlim
  constructor
  · exact ge_of_tendsto' hlim (fun k => sub_nonneg.mp (hfinite k).1)
  · apply le_of_tendsto' hlim
    intro k
    have hk : (8 : ℝ) ≤ ↑(1025 + k : ℕ) := by exact_mod_cast (show 8 ≤ 1025 + k by omega)
    have hs : logTermSlope (↑(1025 + k : ℕ)) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith only [three_halves_le_log hk]) (sq_nonneg _)
    have hlog : Real.log 1025 ≤ 8 := by
      have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1025)
        (by norm_num : (1025 : ℝ) ≤ 2 ^ (11 : ℕ))
      rw [Real.log_pow] at h
      norm_num only [Nat.cast_ofNat] at h
      linarith only [h, Real.log_two_lt_d9]
    have hstart : -logTermSlope 1025 / 8 ≤ 7 / (8 * (1025 : ℝ) ^ 2) := by
      unfold logTermSlope
      norm_num
      linarith only [hlog]
    linarith only [(hfinite k).2, hs, hstart]

/-- Certified enclosure for the first Stieltjes constant. -/
theorem stieltjes_gamma1_enclosure :
    -(7281632 / 100000000 : ℝ) < stieltjesGamma1 ∧
      stieltjesGamma1 < -(7281532 / 100000000 : ℝ) := by
  have hb0 : Encloses stieltjesBlk0_512Iv
      (∑ k ∈ Finset.range 512, Real.log (k + 1 : ℝ) / (k + 1 : ℝ)) := by
    simpa only [Nat.zero_add, Nat.cast_zero, zero_add] using stieltjesBlockEval_sound stieltjesBlk0_512_checked
  have hb1 := stieltjesBlockEval_sound stieltjesBlk1_513_checked
  have hp : Encloses (NIV.add stieltjesBlk0_512Iv stieltjesBlk1_513Iv)
      (∑ k ∈ Finset.range 1025, Real.log (k + 1 : ℝ) / (k + 1 : ℝ)) := by
    have hsplit : (1025 : ℕ) = 512 + 513 := rfl
    rw [hsplit, Finset.sum_range_add]
    convert encloses_add hb0 hb1 using 2
    apply Finset.sum_congr rfl
    intro k _; push_cast <;> ring
  have hs := stieltjesSub1025_checked
  unfold stieltjesSub1025Eval at hs
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
  obtain ⟨l, hl, sq, hsq, tr, htr, ho⟩ := hs
  have ho_eq : NIV.add sq tr = stieltjesSub1025Iv := Option.some.inj ho
  have hl' := encloses_sharpLogPosNat hl
  have hsq' := encloses_div (encloses_mul hl' hl') (encloses_ofNat 2) hsq
  have htr' := encloses_div hl' (encloses_ofNat 2050) htr
  have hsub := encloses_add hsq' htr'
  rw [ho_eq] at hsub
  norm_num only [Nat.cast_ofNat] at hp hsub
  have hp_lo := hp.1
  have hp_hi := hp.2
  have hs_lo := hsub.1
  have hs_hi := hsub.2
  change (23959982250549639154 : ℝ) ≤
    (∑ n ∈ Finset.range 1025, Real.log (n + 1 : ℝ) / (n + 1 : ℝ)) * 1000000000000000000 at hp_lo
  change (∑ n ∈ Finset.range 1025, Real.log (n + 1 : ℝ) / (n + 1 : ℝ)) * 1000000000000000000 ≤
    (23959982250549642414 : ℝ) at hp_hi
  change (24032798566582386060 : ℝ) ≤
    ((Real.log 1025 * Real.log 1025) / 2 + Real.log 1025 / 2050) * 1000000000000000000 at hs_lo
  change ((Real.log 1025 * Real.log 1025) / 2 + Real.log 1025 / 2050) * 1000000000000000000 ≤
    (24032798566582390576 : ℝ) at hs_hi
  have hmid_eq : stieltjesGamma1Mid 1025 =
      (∑ n ∈ Finset.range 1025, Real.log (n + 1 : ℝ) / (n + 1 : ℝ)) -
        ((Real.log 1025 * Real.log 1025) / 2 + Real.log 1025 / 2050) := by
    unfold stieltjesGamma1Mid stieltjesGamma1Seq
    simp only [Nat.cast_ofNat, pow_two, show (2 : ℝ) * 1025 = 2050 by norm_num]
    ring
  have htail := stieltjes_mid_tail
  rw [hmid_eq] at htail
  norm_num at htail
  constructor
  · linarith only [hp_lo, hs_hi, htail.1]
  · linarith only [hp_hi, hs_lo, htail.2]

/-- The first Stieltjes constant lies in an interval of width one millionth. -/
theorem SharpBounds.gamma1_width_at :
    SharpBounds.StieltjesGamma1WidthAt JacobsthalFormal.stieltjesGamma1 (1 / 1000000 : ℝ) := by
  obtain ⟨lower, upper⟩ := stieltjes_gamma1_enclosure
  refine ⟨-(7281632 / 100000000 : ℝ), -(7281532 / 100000000 : ℝ), lower.le, upper.le, ?_⟩
  norm_num


namespace SharpBounds

/-- Certified rational enclosure width W for the first Stieltjes constant γ₁, pinned via its exact limit. -/
def StieltjesGamma1Width (W : ℝ) : Prop :=
  0 < W ∧ ∃ (gamma1 : ℝ) (lo hi : ℚ),
    Filter.Tendsto (fun N : ℕ =>
      (∑ k ∈ Finset.Icc 1 N, Real.log (k : ℝ) / (k : ℝ)) - (Real.log (N : ℝ)) ^ 2 / 2)
      Filter.atTop (nhds gamma1) ∧
    (lo : ℝ) ≤ gamma1 ∧ gamma1 ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W

end SharpBounds

theorem SharpBounds.target_bound : SharpBounds.StieltjesGamma1Width (1 / 1000000 : ℝ) := by
  obtain ⟨hlo, hhi⟩ := stieltjes_gamma1_enclosure
  refine ⟨by norm_num, JacobsthalFormal.stieltjesGamma1,
    -(7281632 / 100000000 : ℚ), -(7281532 / 100000000 : ℚ), ?_, ?_, ?_, ?_⟩
  · apply JacobsthalFormal.tendsto_stieltjesGamma1Seq.congr'
    filter_upwards [] with n
    unfold JacobsthalFormal.stieltjesGamma1Seq
    congr 1
    apply Finset.sum_bij (fun k _ => k + 1)
    · intro k hk
      exact Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩
    · intro a ha b hb h
      omega
    · intro k hk
      obtain ⟨h1, hn⟩ := Finset.mem_Icc.mp hk
      exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k hk
      simp
  · push_cast
    exact hlo.le
  · push_cast
    exact hhi.le
  · norm_num

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

end

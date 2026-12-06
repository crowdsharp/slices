import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Tactic.GCongr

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

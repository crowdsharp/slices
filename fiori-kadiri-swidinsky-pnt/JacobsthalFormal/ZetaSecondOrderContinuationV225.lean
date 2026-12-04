import JacobsthalFormal.ZetaSecondOrderCellV225
import JacobsthalFormal.ZetaEulerContinuationV224
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville

/-! Analytic continuation of the second-order Euler--Maclaurin series across
Re(s) > -1, identification with the pole-removed zeta function G(s), explicit
O(N^(-sigma-1)) truncation bounds, off-line nonvanishing margin certificates,
and Cauchy derivative bounds at s = 1 for gamma_0 and Stieltjes gamma_1. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Set Filter MeasureTheory intervalIntegral Metric
open scoped BigOperators Topology
noncomputable section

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
    simpa only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
      Complex.sub_re, Complex.one_re, neg_sub] using
      Complex.abs_cpow_eq_rpow_re_of_pos (show (0:ℝ) < N+1 by positivity) (1-s)
  have hpow0 : Tendsto (fun N : ℕ => ((s-1)/2)*(N+1:ℂ)^(-s)) atTop (𝓝 0) := by
    have hp : Tendsto (fun N : ℕ => (N+1:ℂ)^(-s)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have h := (tendsto_rpow_neg_atTop (show 0 < s.re by linarith)).comp ht
      convert h using 1
      ext N
      simpa only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
        Complex.neg_re] using
        Complex.abs_cpow_eq_rpow_re_of_pos (show (0:ℝ) < N+1 by positivity) (-s)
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
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1:ℝ) < (2:ℂ).re by norm_num)] with z hz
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
      dsimp only [id_eq]
      rw [show 1-p-1 = -p by ring]
      field_simp [ne_of_gt (sub_pos.mpr hp)]
      ring)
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
  have hsplit := sum_add_tsum_nat_add N hsum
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
    (tsum_le_tsum hterm htail_sum.norm (hpow_sum.mul_left _))
  rw [tsum_mul_left] at h1
  have h2 := rpow_tail_tsum_le hN (p := s.re+2) (by linarith)
  simp only [show -(s.re+2) = -s.re-2 by ring, show s.re+2-1 = s.re+1 by ring] at h2
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring))

/-- Sound off-line nonvanishing certificate criterion: whenever the N-term
partial sum exceeds the truncation radius on Re(s) > -1, zeta(s) != 0. -/
theorem zeta_ne_zero_of_approx2_margin {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : -1 < s.re) (hne : s ≠ 1)
    (hmargin : ‖s-1‖*‖s‖*‖s+1‖ / (12*(s.re+1)*(N:ℝ)^(s.re+1)) < ‖zetaEulerApprox2 N s‖) :
    riemannZeta s ≠ 0 := by
  intro hz
  have hG : zetaPoleRemoved s = 0 := by
    rw [zetaPoleRemoved, Function.update_of_ne hne, hz, mul_zero]
  have herr := zetaPoleRemoved_approx2_error hN hs
  rw [hG, zero_sub, norm_neg] at herr
  linarith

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

/-- First-derivative truncation bound at s = 1 (governing G'(1) = gamma_0). -/
theorem zetaPoleRemoved_deriv_one_approx2_error {N : ℕ} (hN : 1 ≤ N) :
    ‖deriv zetaPoleRemoved 1 - deriv (zetaEulerApprox2 N) 1‖ ≤
      5/(24*(N:ℝ)^(3/2:ℝ)) := by
  let R : ℂ → ℂ := fun w => zetaPoleRemoved w - zetaEulerApprox2 N w
  have hR : Differentiable ℂ R :=
    zetaPoleRemoved_differentiable.sub (zetaEulerApprox2_differentiable N)
  have hd : deriv R 1 = deriv zetaPoleRemoved 1 - deriv (zetaEulerApprox2 N) 1 :=
    ((zetaPoleRemoved_differentiable 1).hasDerivAt.sub ((zetaEulerApprox2_differentiable N 1).hasDerivAt)).deriv
  rw [← hd]
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
    (by norm_num : (0:ℝ) < 1/2) hR.differentiableOn.diffContOnCl
    (C := 5/(48*(N:ℝ)^(3/2:ℝ)))
    (fun w hw => approx2_error_on_half_disk hN (sphere_subset_closedBall hw))
  exact h.trans_eq (by ring)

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

end
end JacobsthalFormal

import JacobsthalFormal.ZetaSecondOrderContinuationV225

/-! Fourth-order Bernoulli--Euler--Maclaurin cells `C_n^{(4)}(s)` via a 5-term
division-free quartic Peano primitive, extending `(s - 1) * riemannZeta s`
analytically across `Re(s) > -3` without the functional equation, Gamma
function, or Fourier analysis. Immediate consequences include exact evaluations
`riemannZeta 0 = -1/2`, `riemannZeta (-1) = -1/12`, the first trivial zero
`riemannZeta (-2) = 0`, and `O(N^(-sigma-3))` critical-strip truncation bounds
(`O(|t|^5 * N^(-7/2))` on `Re(s) = 1/2`). -/
set_option autoImplicit false
namespace JacobsthalFormal
open Set Filter MeasureTheory intervalIntegral Metric
open scoped BigOperators Topology
noncomputable section

def zetaEulerCell4 (n : ℕ) (s : ℂ) : ℂ :=
  zetaEulerCell2 n s + ((s - 1) * s / 12) * (((n + 2 : ℂ) ^ (-s - 1)) - ((n + 1 : ℂ) ^ (-s - 1)))

theorem zetaEulerCell4_differentiable (n : ℕ) : Differentiable ℂ (zetaEulerCell4 n) := by
  have h1 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast (show n + 1 ≠ 0 by omega)
  have h2 : (n + 2 : ℂ) ≠ 0 := by exact_mod_cast (show n + 2 ≠ 0 by omega)
  have hc : Differentiable ℂ (fun s : ℂ => ((s - 1) * s) / 12) :=
    (((differentiable_id.sub_const 1).mul differentiable_id).div_const 12)
  have hp : Differentiable ℂ (fun s : ℂ => (n + 2 : ℂ) ^ (-s - 1) - (n + 1 : ℂ) ^ (-s - 1)) :=
    ((differentiable_id.neg.sub_const 1).const_cpow (.inl h2)).sub
      ((differentiable_id.neg.sub_const 1).const_cpow (.inl h1))
  exact (zetaEulerCell2_differentiable n).add (hc.mul hp)

private def zetaEulerCell4ComplexPrimitive (n : ℕ) (s : ℂ) (z : ℂ) : ℂ :=
  let u : ℂ := z - ((n : ℂ) + 1)
  z ^ (1 - s) +
    ((s - 1) / 24) * (24 * u - 12) * z ^ (-s) +
    ((s - 1) * s / 24) * (12 * u ^ 2 - 12 * u + 2) * z ^ (-s - 1) +
    ((s - 1) * s * (s + 1) / 24) * (4 * u ^ 3 - 6 * u ^ 2 + 2 * u) * z ^ (-s - 2) +
    ((s - 1) * s * (s + 1) * (s + 2) / 24) * (u ^ 2 * (1 - u) ^ 2) * z ^ (-s - 3)

def zetaEulerCell4Primitive (n : ℕ) (s : ℂ) (x : ℝ) : ℂ :=
  zetaEulerCell4ComplexPrimitive n s (x : ℂ)

theorem zetaEulerCell4Primitive_endpoints (n : ℕ) (s : ℂ) :
    zetaEulerCell4Primitive n s (n + 2) - zetaEulerCell4Primitive n s (n + 1) =
      zetaEulerCell4 n s := by
  unfold zetaEulerCell4Primitive zetaEulerCell4ComplexPrimitive zetaEulerCell4 zetaEulerCell2
  dsimp only
  push_cast
  ring

private theorem zetaEulerCell4ComplexPrimitive_hasDeriv {z : ℂ}
    (hz : z ∈ Complex.slitPlane) (n : ℕ) (s : ℂ) :
    HasDerivAt (zetaEulerCell4ComplexPrimitive n s)
      (-((s - 1) * s * (s + 1) * (s + 2) * (s + 3) / 24) *
        ((z - ((n : ℂ) + 1)) ^ 2 * (((n : ℂ) + 2) - z) ^ 2) * z ^ (-s - 4)) z := by
  have hp1 : HasDerivAt (fun w : ℂ => w ^ (1 - s)) ((1 - s) * z ^ (-s)) z := by
    convert (hasDerivAt_id z).cpow_const (c := 1 - s) hz using 1
    simp only [id_eq]
    rw [show 1 - s - 1 = -s by ring]; ring
  have hp2 : HasDerivAt (fun w : ℂ => w ^ (-s)) (-s * z ^ (-s - 1)) z := by
    simpa using (hasDerivAt_id z).cpow_const (c := -s) hz
  have hp3 : HasDerivAt (fun w : ℂ => w ^ (-s - 1)) ((-s - 1) * z ^ (-s - 2)) z := by
    convert (hasDerivAt_id z).cpow_const (c := -s - 1) hz using 1
    simp only [id_eq]
    rw [show -s - 1 - 1 = -s - 2 by ring]; ring
  have hp4 : HasDerivAt (fun w : ℂ => w ^ (-s - 2)) ((-s - 2) * z ^ (-s - 3)) z := by
    convert (hasDerivAt_id z).cpow_const (c := -s - 2) hz using 1
    simp only [id_eq]
    rw [show -s - 2 - 1 = -s - 3 by ring]; ring
  have hp5 : HasDerivAt (fun w : ℂ => w ^ (-s - 3)) ((-s - 3) * z ^ (-s - 4)) z := by
    convert (hasDerivAt_id z).cpow_const (c := -s - 3) hz using 1
    simp only [id_eq]
    rw [show -s - 3 - 1 = -s - 4 by ring]; ring
  let a : ℂ := (n : ℂ) + 1
  have hu : HasDerivAt (fun w : ℂ => w - a) 1 z := (hasDerivAt_id z).sub_const a
  have hq1 : HasDerivAt (fun w : ℂ => 24 * (w - a) - 12) 24 z := by
    convert (hu.const_mul 24).sub_const 12 using 1; ring
  have hq2 : HasDerivAt (fun w : ℂ => 12 * (w - a) ^ 2 - 12 * (w - a) + 2)
      (24 * (z - a) - 12) z := by
    convert (((hu.pow 2).const_mul 12).sub (hu.const_mul 12)).add_const 2 using 1
    push_cast; ring
  have hq3 : HasDerivAt (fun w : ℂ => 4 * (w - a) ^ 3 - 6 * (w - a) ^ 2 + 2 * (w - a))
      (12 * (z - a) ^ 2 - 12 * (z - a) + 2) z := by
    convert (((hu.pow 3).const_mul 4).sub ((hu.pow 2).const_mul 6)).add (hu.const_mul 2) using 1
    push_cast; ring
  have hq4 : HasDerivAt (fun w : ℂ => (w - a) ^ 2 * (1 - (w - a)) ^ 2)
      (4 * (z - a) ^ 3 - 6 * (z - a) ^ 2 + 2 * (z - a)) z := by
    have h1u : HasDerivAt (fun w : ℂ => 1 - (w - a)) (-1) z := by
      simpa only [zero_sub] using (hasDerivAt_const z 1).sub hu
    convert (hu.pow 2).mul (h1u.pow 2) using 1
    push_cast; ring
  unfold zetaEulerCell4ComplexPrimitive
  dsimp only
  have htot := (((hp1.add ((hq1.const_mul ((s - 1) / 24)).mul hp2)).add
    ((hq2.const_mul ((s - 1) * s / 24)).mul hp3)).add
    ((hq3.const_mul ((s - 1) * s * (s + 1) / 24)).mul hp4)).add
    ((hq4.const_mul ((s - 1) * s * (s + 1) * (s + 2) / 24)).mul hp5)
  convert htot using 1
  dsimp [a]
  ring

theorem zetaEulerCell4Primitive_hasDeriv {x : ℝ} (hx : 0 < x) (n : ℕ) (s : ℂ) :
    HasDerivAt (zetaEulerCell4Primitive n s)
      (-((s - 1) * s * (s + 1) * (s + 2) * (s + 3) / 24) *
        (((x : ℂ) - ((n : ℂ) + 1)) ^ 2 * (((n : ℂ) + 2) - (x : ℂ)) ^ 2) *
        (x : ℂ) ^ (-s - 4)) x := by
  have hslit : (x : ℂ) ∈ Complex.slitPlane := by simp [Complex.slitPlane, hx]
  exact (zetaEulerCell4ComplexPrimitive_hasDeriv hslit n s).comp_ofReal

private theorem zetaEulerCell4_kernel_continuousOn (n : ℕ) (s : ℂ) :
    ContinuousOn (fun x : ℝ =>
      (((x : ℂ) - ((n : ℂ) + 1)) ^ 2 * (((n : ℂ) + 2) - (x : ℂ)) ^ 2) * (x : ℂ) ^ (-s - 4))
      (uIcc (n + 1 : ℝ) (n + 2)) := by
  apply continuousOn_of_forall_continuousAt
  intro x hx
  rw [uIcc_of_le (by linarith : (n + 1 : ℝ) ≤ n + 2)] at hx
  have hx0 : 0 < x := lt_of_lt_of_le (by positivity : (0 : ℝ) < n + 1) hx.1
  have hc1 : ContinuousAt (fun y : ℝ =>
      (((y : ℂ) - ((n : ℂ) + 1)) ^ 2 * (((n : ℂ) + 2) - (y : ℂ)) ^ 2)) x :=
    (((Complex.continuous_ofReal.continuousAt.sub continuousAt_const).pow 2).mul
      ((continuousAt_const.sub Complex.continuous_ofReal.continuousAt).pow 2))
  have hc2 : ContinuousAt (fun y : ℝ => (y : ℂ) ^ (-s - 4)) x :=
    (((hasDerivAt_id (x:ℂ)).cpow_const (c := -s-4)
      (by simp [Complex.slitPlane, hx0])).comp_ofReal).continuousAt
  exact hc1.mul hc2

/-- Division-free fourth-order Peano--Bernoulli integral representation, valid for all `s : ℂ`. -/
theorem zetaEulerCell4_integral (n : ℕ) (s : ℂ) :
    zetaEulerCell4 n s = (-((s - 1) * s * (s + 1) * (s + 2) * (s + 3) / 24)) *
      ∫ x : ℝ in (n + 1)..(n + 2),
        (((x : ℂ) - (n + 1)) ^ 2 * ((n + 2) - (x : ℂ)) ^ 2) * (x : ℂ) ^ (-s - 4) := by
  have hint : IntervalIntegrable
      (fun x : ℝ => (((x : ℂ) - ((n : ℂ) + 1)) ^ 2 * (((n : ℂ) + 2) - (x : ℂ)) ^ 2) * (x : ℂ) ^ (-s - 4))
      volume (n + 1) (n + 2) :=
    (zetaEulerCell4_kernel_continuousOn n s).intervalIntegrable
  have hd : ∀ x ∈ uIcc (n + 1 : ℝ) (n + 2),
      HasDerivAt (zetaEulerCell4Primitive n s)
        ((-((s - 1) * s * (s + 1) * (s + 2) * (s + 3) / 24)) *
          ((((x : ℂ) - ((n : ℂ) + 1)) ^ 2 * (((n : ℂ) + 2) - (x : ℂ)) ^ 2) * (x : ℂ) ^ (-s - 4))) x := by
    intro x hx
    rw [uIcc_of_le (by linarith : (n + 1 : ℝ) ≤ n + 2)] at hx
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity : (0 : ℝ) < n + 1) hx.1
    convert zetaEulerCell4Primitive_hasDeriv hx0 n s using 1
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hint.const_mul (-((s - 1) * s * (s + 1) * (s + 2) * (s + 3) / 24)))
  rw [intervalIntegral.integral_const_mul, zetaEulerCell4Primitive_endpoints] at h
  simpa using h.symm

theorem bernoulliKernel4_integral (n : ℕ) :
    (∫ x : ℝ in (n + 1)..(n + 2), (x - (n + 1)) ^ 2 * ((n + 2) - x) ^ 2) = 1 / 30 := by
  have hc : Continuous (fun x : ℝ => (x - (n + 1)) ^ 2 * ((n + 2) - x) ^ 2) :=
    ((continuous_id.sub continuous_const).pow 2).mul ((continuous_const.sub continuous_id).pow 2)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (n + 1 : ℝ)) (b := n + 2)
    (f := fun x : ℝ => (x - (n + 1)) ^ 3 / 3 - (x - (n + 1)) ^ 4 / 2 + (x - (n + 1)) ^ 5 / 5)
    (f' := fun x : ℝ => (x - (n + 1)) ^ 2 * ((n + 2) - x) ^ 2)
    (fun x _ => by
      have hu : HasDerivAt (fun y : ℝ => y - (n + 1 : ℝ)) 1 x := (hasDerivAt_id x).sub_const (n + 1 : ℝ)
      convert (((hu.pow 3).div_const 3).sub ((hu.pow 4).div_const 2)).add ((hu.pow 5).div_const 5) using 1
      push_cast; ring)
    (hc.intervalIntegrable _ _)
  rw [h]
  ring

/-- Summable `O((n+1)^(-sigma-4))` bound across `Re(s) > -3`. -/
theorem zetaEulerCell4_norm_bound {s : ℂ} (hs : -3 < s.re) (n : ℕ) :
    ‖zetaEulerCell4 n s‖ ≤
      (1 / 720 : ℝ) * ‖s - 1‖ * ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ *
        (n + 1 : ℝ) ^ (-s.re - 4) := by
  rw [zetaEulerCell4_integral, norm_mul]
  have hn0 : (0 : ℝ) < n + 1 := by positivity
  have hc : Continuous (fun x : ℝ =>
      (n + 1 : ℝ) ^ (-s.re - 4) * ((x - (n + 1)) ^ 2 * ((n + 2) - x) ^ 2)) :=
    continuous_const.mul (((continuous_id.sub continuous_const).pow 2).mul
      ((continuous_const.sub continuous_id).pow 2))
  have hint := intervalIntegral.norm_integral_le_of_norm_le
    (μ := volume)
    (a := (n + 1 : ℝ)) (b := n + 2)
    (f := fun x : ℝ => (((x : ℂ) - (n + 1)) ^ 2 * ((n + 2) - (x : ℂ)) ^ 2) * (x : ℂ) ^ (-s - 4))
    (g := fun x : ℝ => (n + 1 : ℝ) ^ (-s.re - 4) * ((x - (n + 1)) ^ 2 * ((n + 2) - x) ^ 2))
    (by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
      rw [uIoc_of_le (by linarith : (n + 1 : ℝ) ≤ n + 2)] at hx
      have hx0 : 0 < x := lt_of_lt_of_le hn0 hx.1.le
      have hker_nn : 0 ≤ (x - (n + 1)) ^ 2 * ((n + 2) - x) ^ 2 := by positivity
      have hcast : ((x : ℂ) - (n + 1)) ^ 2 * ((n + 2) - (x : ℂ)) ^ 2 =
          ((((x - (n + 1)) ^ 2 * ((n + 2) - x) ^ 2) : ℝ) : ℂ) := by push_cast; ring
      rw [hcast, norm_mul, Complex.norm_real, Real.norm_of_nonneg hker_nn,
        Complex.abs_cpow_eq_rpow_re_of_pos hx0]
      simp only [Complex.sub_re, Complex.neg_re, Complex.re_ofNat]
      exact (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hn0 hx.1.le (by linarith)) hker_nn).trans_eq (by ring))
    (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, bernoulliKernel4_integral,
    abs_of_nonneg (by positivity)] at hint
  have h24norm : ‖(24 : ℂ)‖ = 24 := by norm_num
  have hpre : ‖-((s - 1) * s * (s + 1) * (s + 2) * (s + 3) / (24 : ℂ))‖ =
      (1 / 24 : ℝ) * ‖s - 1‖ * ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ := by
    rw [norm_neg, norm_div, norm_mul, norm_mul, norm_mul, norm_mul, h24norm]
    ring
  rw [hpre]
  exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq (by ring)

theorem zetaEulerCell4_summable {s : ℂ} (hs : -3 < s.re) :
    Summable (fun n => zetaEulerCell4 n s) := by
  have h : Summable (fun n : ℕ => (n + 1 : ℝ) ^ (-s.re - 4)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -s.re - 4 < -1))
  apply Summable.of_norm
  exact (h.mul_left ((1 / 720 : ℝ) * ‖s - 1‖ * ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖)).of_nonneg_of_le
    (fun _ => norm_nonneg _) (zetaEulerCell4_norm_bound hs)

def zetaEulerRegularized4 (s : ℂ) : ℂ :=
  (s + 1) / 2 + (s - 1) * s / 12 + ∑' n, zetaEulerCell4 n s

def zetaEulerApprox4 (N : ℕ) (s : ℂ) : ℂ :=
  (s + 1) / 2 + (s - 1) * s / 12 + ∑ n ∈ Finset.range N, zetaEulerCell4 n s

theorem zetaEulerCell4_partial_sum (N : ℕ) (s : ℂ) :
    zetaEulerApprox4 N s =
      zetaEulerApprox2 N s + ((s - 1) * s / 12) * ((N + 1 : ℂ) ^ (-s - 1)) := by
  unfold zetaEulerApprox4
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, zetaEulerApprox2,
      Nat.cast_zero, zero_add, Complex.one_cpow, mul_one]
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    unfold zetaEulerApprox2 zetaEulerCell4
    rw [Finset.sum_range_succ]
    simp only [Nat.cast_add, Nat.cast_one]
    have he : (N : ℂ) + 1 + 1 = N + 2 := by ring
    rw [he]
    ring

theorem zetaEulerRegularized4_differentiableAt {s : ℂ} (hs : -3 < s.re) :
    DifferentiableAt ℂ zetaEulerRegularized4 s := by
  let σ₀ : ℝ := (s.re - 3) / 2
  have hσ₀_gt : -3 < σ₀ := by dsimp [σ₀]; linarith
  have hσ₀_lt : σ₀ < s.re := by dsimp [σ₀]; linarith
  let B : ℝ := (‖s - 1‖ + 1) * (‖s‖ + 1) * (‖s + 1‖ + 1) * (‖s + 2‖ + 1) * (‖s + 3‖ + 1)
  let U : Set ℂ := {w | σ₀ < w.re ∧ ‖w - 1‖ < ‖s - 1‖ + 1 ∧ ‖w‖ < ‖s‖ + 1 ∧
    ‖w + 1‖ < ‖s + 1‖ + 1 ∧ ‖w + 2‖ < ‖s + 2‖ + 1 ∧ ‖w + 3‖ < ‖s + 3‖ + 1}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt (continuous_id.sub continuous_const).norm continuous_const).inter
        ((isOpen_lt continuous_norm continuous_const).inter
          ((isOpen_lt (continuous_id.add continuous_const).norm continuous_const).inter
            ((isOpen_lt (continuous_id.add continuous_const).norm continuous_const).inter
              (isOpen_lt (continuous_id.add continuous_const).norm continuous_const)))))
  have hsU : s ∈ U := ⟨hσ₀_lt, by linarith, by linarith, by linarith, by linarith, by linarith⟩
  let C : ℝ := (1 / 720 : ℝ) * B
  have hsum : Summable (fun n : ℕ => C * (n + 1 : ℝ) ^ (-σ₀ - 4)) := by
    have h : Summable (fun n : ℕ => (n + 1 : ℝ) ^ (-σ₀ - 4)) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -σ₀ - 4 < -1))
    exact h.mul_left C
  have hb : ∀ n (w : ℂ), w ∈ U → ‖zetaEulerCell4 n w‖ ≤ C * (n + 1 : ℝ) ^ (-σ₀ - 4) := by
    intro n w hw
    have hw_re : -3 < w.re := lt_trans hσ₀_gt hw.1
    apply (zetaEulerCell4_norm_bound hw_re n).trans
    rcases hw with ⟨hw0, h1, h2, h3, h4, h5⟩
    have hp12 := mul_le_mul h1.le h2.le (norm_nonneg _) (by positivity)
    have hp123 := mul_le_mul hp12 h3.le (norm_nonneg _) (by positivity)
    have hp1234 := mul_le_mul hp123 h4.le (norm_nonneg _) (by positivity)
    have hp5_all := mul_le_mul hp1234 h5.le (norm_nonneg _) (by positivity)
    calc
      (1 / 720 : ℝ) * ‖w - 1‖ * ‖w‖ * ‖w + 1‖ * ‖w + 2‖ * ‖w + 3‖ * (n + 1 : ℝ) ^ (-w.re - 4)
        ≤ C * (n + 1 : ℝ) ^ (-w.re - 4) := by
          dsimp only [C, B]
          have hrp : 0 ≤ (n + 1 : ℝ) ^ (-w.re - 4) := Real.rpow_nonneg (by positivity) _
          have hm := mul_le_mul_of_nonneg_left hp5_all (by norm_num : (0 : ℝ) ≤ 1 / 720)
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hm hrp
      _ ≤ C * (n + 1 : ℝ) ^ (-σ₀ - 4) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le
            (by have := Nat.cast_nonneg (α := ℝ) n; linarith) (by linarith))
          (by dsimp [C, B]; positivity)
  have hd := Complex.differentiableOn_tsum_of_summable_norm hsum
    (fun n => (zetaEulerCell4_differentiable n).differentiableOn) hU hb
  have hhead : DifferentiableAt ℂ (fun w : ℂ => (w + 1) / 2 + (w - 1) * w / 12) s :=
    (((differentiableAt_id.add_const 1).div_const 2)).add
      (((differentiableAt_id.sub_const 1).mul differentiableAt_id).div_const 12)
  exact hhead.add (hd.differentiableAt (hU.mem_nhds hsU))

/-- Agreement of `zetaEulerRegularized4` with `zetaEulerRegularized2` on `Re(s) > 0`. -/
theorem zetaEulerRegularized4_eq_right {s : ℂ} (hs : 0 < s.re) :
    zetaEulerRegularized4 s = zetaEulerRegularized2 s := by
  have hconv4 : Tendsto (fun N : ℕ => zetaEulerApprox4 N s) atTop
      (𝓝 (zetaEulerRegularized4 s)) := by
    unfold zetaEulerApprox4 zetaEulerRegularized4
    exact ((zetaEulerCell4_summable (by linarith)).hasSum.tendsto_sum_nat).const_add _
  have hconv2 : Tendsto (fun N : ℕ => zetaEulerApprox2 N s) atTop
      (𝓝 (zetaEulerRegularized2 s)) := by
    unfold zetaEulerApprox2 zetaEulerRegularized2
    exact ((zetaEulerCell2_summable (by linarith)).hasSum.tendsto_sum_nat).const_add _
  have htail : Tendsto (fun N : ℕ => ((s - 1) * s / 12) * ((N + 1 : ℂ) ^ (-s - 1))) atTop (𝓝 0) := by
    have ht : Tendsto (fun N : ℕ => (N+1:ℝ)) atTop atTop :=
      tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
    have hp : Tendsto (fun N : ℕ => (N+1:ℂ)^(-s-1)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      have h := (tendsto_rpow_neg_atTop (show 0 < s.re+1 by linarith)).comp ht
      convert h using 1
      ext N
      simpa only [Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
        Complex.sub_re, Complex.neg_re, Complex.one_re, neg_add_rev,
        add_comm (-1:ℝ), sub_eq_add_neg] using
        Complex.abs_cpow_eq_rpow_re_of_pos (show (0:ℝ) < N+1 by positivity) (-s-1)
    simpa only [mul_zero] using hp.const_mul ((s-1)*s/12)
  have hsum := hconv2.add htail
  rw [add_zero] at hsum
  have heq : (fun N : ℕ => zetaEulerApprox2 N s + ((s - 1) * s / 12) * ((N + 1 : ℂ) ^ (-s - 1))) =
      fun N : ℕ => zetaEulerApprox4 N s :=
    funext (fun N => (zetaEulerCell4_partial_sum N s).symm)
  rw [heq] at hsum
  exact tendsto_nhds_unique hconv4 hsum

/-- Analytic continuation identification `zetaPoleRemoved s = zetaEulerRegularized4 s`
across the entire half-plane `Re(s) > -3`. -/
theorem zetaPoleRemoved_eq_regularized4 {s : ℂ} (hs : -3 < s.re) :
    zetaPoleRemoved s = zetaEulerRegularized4 s := by
  let U : Set ℂ := {w | -3 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conn : IsPreconnected U :=
    ((convex_Ioi (-3:ℝ)).linear_preimage Complex.reLm).isPreconnected
  have ha1 : AnalyticOnNhd ℂ zetaPoleRemoved U :=
    fun z _ => zetaPoleRemoved_differentiable.analyticAt z
  have ha2 : AnalyticOnNhd ℂ zetaEulerRegularized4 U := by
    apply DifferentiableOn.analyticOnNhd _ hU_open
    exact fun w hw => (zetaEulerRegularized4_differentiableAt hw).differentiableWithinAt
  have h1U : (1 : ℂ) ∈ U := by change (-3 : ℝ) < (1 : ℂ).re; norm_num
  have hev : zetaPoleRemoved =ᶠ[𝓝 (1 : ℂ)] zetaEulerRegularized4 := by
    have hV : {w : ℂ | 0 < w.re} ∈ 𝓝 (1 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by change (0 : ℝ) < (1 : ℂ).re; norm_num)
    filter_upwards [hV] with w hw
    have hw1 : -1 < w.re := by change 0 < w.re at hw; linarith
    rw [← zetaEulerRegularized2_eq_poleRemoved hw1, zetaEulerRegularized4_eq_right hw]
  exact ha1.eqOn_of_preconnected_of_eventuallyEq ha2 hU_conn h1U hev hs

theorem zetaEulerCell4_at_zero (n : ℕ) : zetaEulerCell4 n 0 = 0 := by
  rw [zetaEulerCell4_integral]; simp

theorem zetaEulerCell4_at_neg_one (n : ℕ) : zetaEulerCell4 n (-1) = 0 := by
  rw [zetaEulerCell4_integral]; norm_num

theorem zetaEulerCell4_at_neg_two (n : ℕ) : zetaEulerCell4 n (-2) = 0 := by
  rw [zetaEulerCell4_integral]; norm_num

theorem zetaPoleRemoved_zero_eq : zetaPoleRemoved 0 = 1 / 2 := by
  rw [zetaPoleRemoved_eq_regularized4 (by norm_num : (-3 : ℝ) < (0 : ℂ).re)]
  unfold zetaEulerRegularized4
  simp [zetaEulerCell4_at_zero]

theorem zetaPoleRemoved_neg_one_eq : zetaPoleRemoved (-1) = 1 / 6 := by
  rw [zetaPoleRemoved_eq_regularized4 (by norm_num : (-3 : ℝ) < (-1 : ℂ).re)]
  unfold zetaEulerRegularized4
  simp [zetaEulerCell4_at_neg_one]
  norm_num

theorem zetaPoleRemoved_neg_two_eq : zetaPoleRemoved (-2) = 0 := by
  rw [zetaPoleRemoved_eq_regularized4 (by norm_num : (-3 : ℝ) < (-2 : ℂ).re)]
  unfold zetaEulerRegularized4
  simp [zetaEulerCell4_at_neg_two]
  norm_num

/-- Exact special value `ζ(0) = -1/2` proved directly from vanishing Euler cells. -/
theorem riemannZeta_zero_eq : riemannZeta 0 = -(1 / 2 : ℂ) := by
  have h := zetaPoleRemoved_zero_eq
  rw [zetaPoleRemoved, Function.update_of_ne (by norm_num : (0 : ℂ) ≠ 1)] at h
  calc
    riemannZeta 0 = -(((0 : ℂ) - 1) * riemannZeta 0) := by ring
    _ = -(1 / 2 : ℂ) := by rw [h]

/-- Exact special value `ζ(-1) = -1/12` proved without Gamma or functional equation. -/
theorem riemannZeta_neg_one_eq : riemannZeta (-1) = -(1 / 12 : ℂ) := by
  have h := zetaPoleRemoved_neg_one_eq
  rw [zetaPoleRemoved, Function.update_of_ne (by norm_num : (-1 : ℂ) ≠ 1)] at h
  calc
    riemannZeta (-1) = (-(1 / 2 : ℂ)) * (((-1 : ℂ) - 1) * riemannZeta (-1)) := by ring
    _ = (-(1 / 2 : ℂ)) * (1 / 6 : ℂ) := by rw [h]
    _ = -(1 / 12 : ℂ) := by norm_num

/-- First trivial zero `ζ(-2) = 0` proved without Gamma or functional equation. -/
theorem riemannZeta_neg_two_eq : riemannZeta (-2) = 0 := by
  have h := zetaPoleRemoved_neg_two_eq
  rw [zetaPoleRemoved, Function.update_of_ne (by norm_num : (-2 : ℂ) ≠ 1)] at h
  calc
    riemannZeta (-2) = (-(1 / 3 : ℂ)) * (((-2 : ℂ) - 1) * riemannZeta (-2)) := by ring
    _ = (-(1 / 3 : ℂ)) * 0 := by rw [h]
    _ = 0 := by norm_num

/-- Fourth-order truncation error across `Re(s) > -3`, giving `O(|t|^5 * N^(-7/2))`
on the critical line `Re(s) = 1/2`. -/
theorem zetaPoleRemoved_approx4_error {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : -3 < s.re) :
    ‖zetaPoleRemoved s - zetaEulerApprox4 N s‖ ≤
      ‖s - 1‖ * ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ /
        (720 * (s.re + 3) * (N : ℝ) ^ (s.re + 3)) := by
  rw [zetaPoleRemoved_eq_regularized4 hs]
  unfold zetaEulerRegularized4 zetaEulerApprox4
  have hsplit := sum_add_tsum_nat_add N (zetaEulerCell4_summable hs)
  have hsub : (s + 1) / 2 + (s - 1) * s / 12 + (∑' n, zetaEulerCell4 n s) -
      ((s + 1) / 2 + (s - 1) * s / 12 + ∑ n ∈ Finset.range N, zetaEulerCell4 n s) =
      ∑' k, zetaEulerCell4 (k + N) s := by
    rw [← hsplit]; ring
  rw [hsub]
  have hsum_norm : Summable (fun k : ℕ => ‖zetaEulerCell4 (k + N) s‖) :=
    ((summable_nat_add_iff N).mpr (zetaEulerCell4_summable hs)).norm
  have hpow_sum : Summable (fun k : ℕ => (k + N + 1 : ℝ) ^ (-(s.re + 4))) := by
    have h1 : Summable (fun n : ℕ => (n + 1 : ℝ) ^ (-(s.re + 4))) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow.mpr (by linarith : -(s.re + 4) < -1))
    simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using (summable_nat_add_iff N).mpr h1
  let P5 : ℝ := ‖s - 1‖ * ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖
  have hrpow := rpow_tail_tsum_le hN (p := s.re + 4) (by linarith)
  rw [show s.re + 4 - 1 = s.re + 3 by ring] at hrpow
  calc
    ‖∑' k, zetaEulerCell4 (k + N) s‖ ≤ ∑' k, ‖zetaEulerCell4 (k + N) s‖ :=
      norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' k : ℕ, ((1 / 720 : ℝ) * P5) * (k + N + 1 : ℝ) ^ (-(s.re + 4)) := by
      apply tsum_le_tsum _ hsum_norm (hpow_sum.mul_left _)
      intro k
      have hb := zetaEulerCell4_norm_bound hs (k + N)
      dsimp [P5]
      rw [show -s.re - 4 = -(s.re + 4) by ring] at hb
      simpa only [Nat.cast_add, Nat.cast_one, mul_assoc] using hb
    _ = ((1 / 720 : ℝ) * P5) * ∑' k : ℕ, (k + N + 1 : ℝ) ^ (-(s.re + 4)) := tsum_mul_left
    _ ≤ ((1 / 720 : ℝ) * P5) * (1 / ((s.re + 3) * (N : ℝ) ^ (s.re + 3))) :=
      mul_le_mul_of_nonneg_left hrpow (by dsimp [P5]; positivity)
    _ = P5 / (720 * (s.re + 3) * (N : ℝ) ^ (s.re + 3)) := by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

end
end JacobsthalFormal

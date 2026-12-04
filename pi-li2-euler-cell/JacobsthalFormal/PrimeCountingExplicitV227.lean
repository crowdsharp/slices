import JacobsthalFormal.ZetaConstantsCertifiedV226
import JacobsthalFormal.MertensCanonicalTailIdentityV224
import JacobsthalFormal.MertensWeightedAnalyticLimitV224

/-! Unconditional explicit transfer from `primeThetaSummatory` (`θ(x)`) to the
classical prime-counting function `π(x)` (`primeCountingReal`) and the offset
logarithmic integral `Li_2(x) = ∫_2^x dt / log t` (`offsetLogIntegral`), proving:
  1. Exact Chebyshev--Abel identity `π(x) = θ(x)/log x + ∫_2^x θ(t)/(t log^2 t) dt`,
  2. Exact Riemann--de la Vallee Poussin identity
     `π(x) - Li_2(x) = (θ(x)-x)/log x + 2/log 2 + ∫_2^x (θ(t)-t)/(t log^2 t) dt`,
  3. Integration by parts `Li_2(x) = x/log x - 2/log 2 + ∫_2^x dt/(log t)^2` and
     `|Li_2(x) - x/log x| ≤ 160 * x / (log x)^2` (`x ≥ e^4`),
  4. Explicit single-term logarithmic-integral PNT bound
     `|π(x) - Li_2(x)| ≤ 11590 * C_sharp * x / (log x)^4` (`x ≥ e^4`),
  5. Quantitative Prime Number Theorem
     `|π(x) * log x / x - 1| ≤ 160 / log x + 11590 * C_sharp / (log x)^3` (`x ≥ e^4`)
     and the classical asymptotic `lim_{x -> ∞} π(x) * log x / x = 1`. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace JacobsthalFormal
open JacobsthalLean MeasureTheory intervalIntegral Filter Set
open scoped Topology BigOperators
noncomputable section

private theorem exp_one_ge_two : (2 : ℝ) ≤ Real.exp 1 := by
  have h := exp1CertIv_sound.1
  norm_num [exp1CertIv, ivScale] at h
  linarith

private theorem exp_four_ge_sixteen : (16 : ℝ) ≤ (Real.exp 1) ^ 4 := by
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) exp_one_ge_two 4
  norm_num at h ⊢
  exact h

private theorem two_exp_sq_le_exp_four : (2 * Real.exp 1) ^ 2 ≤ (Real.exp 1) ^ 4 := by
  have h : 2 * Real.exp 1 ≤ (Real.exp 1) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right exp_one_ge_two (Real.exp_pos 1).le
    nlinarith only [hm]
  calc
    (2 * Real.exp 1) ^ 2 ≤ ((Real.exp 1) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h 2
    _ = (Real.exp 1) ^ 4 := by ring

/-- Real-valued prime-counting function `π(x) = ∑_{p ≤ x} 1`. -/
def primeCountingReal (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 : ℝ)

/-- Offset logarithmic integral `Li_2(x) = ∫_2^x dt / log t`. -/
def offsetLogIntegral (x : ℝ) : ℝ :=
  ∫ t in (2 : ℝ)..x, 1 / Real.log t

theorem primeCountingReal_two : primeCountingReal 2 = 1 := by
  unfold primeCountingReal
  have hf : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  rw [hf, Finset.sum_filter]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty]
  have h0 : ¬ (0 : ℕ).Prime := by decide
  have h1 : ¬ (1 : ℕ).Prime := by decide
  have h2 : (2 : ℕ).Prime := Nat.prime_two
  simp [h0, h1, h2]

theorem primeThetaSummatory_two : primeThetaSummatory 2 = Real.log 2 := by
  unfold primeThetaSummatory
  have hf : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  rw [hf, Finset.sum_filter]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.range_zero, Finset.sum_empty]
  have h0 : ¬ (0 : ℕ).Prime := by decide
  have h1 : ¬ (1 : ℕ).Prime := by decide
  have h2 : (2 : ℕ).Prime := Nat.prime_two
  simp [h0, h1, h2]

private theorem primeCountingReal_window {x : ℝ} (hx : 2 ≤ x) :
    primeCountingReal x - 1 =
      ∑ k ∈ Finset.Ioc 2 ⌊x⌋₊, (1 / Real.log (k : ℝ)) * primeThetaWeight k := by
  have hf2 : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  have hunion : Finset.range (⌊x⌋₊ + 1) = Finset.range 3 ∪ Finset.Ioc 2 ⌊x⌋₊ := by
    ext k
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
    have hle : 2 ≤ ⌊x⌋₊ := by rw [← hf2]; exact Nat.floor_le_floor hx
    omega
  have hdisj : Disjoint (Finset.range 3) (Finset.Ioc 2 ⌊x⌋₊) := by
    apply Finset.disjoint_left.mpr
    intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Ioc] at hk1 hk2
    omega
  have hcr : primeCountingReal x =
      (∑ k ∈ Finset.range 3, if k.Prime then (1 : ℝ) else 0) +
        ∑ k ∈ Finset.Ioc 2 ⌊x⌋₊, if k.Prime then (1 : ℝ) else 0 := by
    unfold primeCountingReal
    rw [Finset.sum_filter, hunion, Finset.sum_union hdisj]
  have hbase : (∑ k ∈ Finset.range 3, if k.Prime then (1 : ℝ) else 0) = 1 := by
    have h2 := primeCountingReal_two
    unfold primeCountingReal at h2
    rw [hf2, Finset.sum_filter] at h2
    exact h2
  rw [hcr, hbase, add_sub_cancel_left]
  apply Finset.sum_congr rfl
  intro k hk
  have hk2 : 2 < k := (Finset.mem_Ioc.mp hk).1
  have hlog_ne : Real.log (k : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < k by omega))).ne'
  unfold primeThetaWeight
  split_ifs
  · field_simp [hlog_ne]
  · ring

/-- Exact Chebyshev--Abel identity expressing `π(x)` in terms of `θ(x)`. -/
theorem primeCountingReal_abel_theta_identity {x : ℝ} (hx : 2 ≤ x) :
    primeCountingReal x =
      primeThetaSummatory x / Real.log x +
        ∫ t in (2 : ℝ)..x, primeThetaSummatory t / (t * (Real.log t) ^ 2) := by
  have hf : ∀ t ∈ Icc (2 : ℝ) x, DifferentiableAt ℝ (fun u : ℝ => 1 / Real.log u) t :=
    fun t ht => (mertens_inv_log_hasDeriv (by linarith [ht.1] : 1 < t)).differentiableAt
  have hdf : ContinuousOn (deriv (fun u : ℝ => 1 / Real.log u)) (Icc (2 : ℝ) x) :=
    mertens_inv_log_deriv_continuous (by norm_num : (1 : ℝ) < 2)
  have h := support_abel_error_identity primeThetaWeight
    (f := fun u : ℝ => 1 / Real.log u) (G := fun _ => (0 : ℝ))
    (a := 2) (b := x) (by norm_num) hx hf (fun _ _ => differentiableAt_const 0)
    hdf (by simpa [deriv_const'] using continuousOn_const)
  have hf2 : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  rw [hf2, ← primeCountingReal_window hx] at h
  simp only [deriv_const', mul_zero, integral_zero, zero_add, sub_zero,
    ← primeThetaSummatory_eq_cumulative, primeThetaSummatory_two] at h
  have hlog2_ne : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h1 : (1 / Real.log (2 : ℝ)) * Real.log (2 : ℝ) = 1 := by field_simp [hlog2_ne]
  have hi : (∫ t in (2 : ℝ)..x, deriv (fun u : ℝ => 1 / Real.log u) t * primeThetaSummatory t) =
      -(∫ t in (2 : ℝ)..x, primeThetaSummatory t / (t * (Real.log t) ^ 2)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    dsimp only
    rw [(mertens_inv_log_hasDeriv (by linarith [ht.1] : 1 < t)).deriv]
    ring
  rw [h1, hi] at h
  simp only [intervalIntegral.integral_zero] at h
  have hbx : (1 / Real.log x) * primeThetaSummatory x = primeThetaSummatory x / Real.log x :=
    by ring
  linarith

/-- Exact Riemann--de la Vallee Poussin identity for `π(x) - Li_2(x)`. -/
theorem primeCountingReal_sub_offsetLogIntegral_identity {x : ℝ} (hx : 2 ≤ x) :
    primeCountingReal x - offsetLogIntegral x =
      (primeThetaSummatory x - x) / Real.log x + 2 / Real.log 2 +
        ∫ t in (2 : ℝ)..x, (primeThetaSummatory t - t) / (t * (Real.log t) ^ 2) := by
  have hf : ∀ t ∈ Icc (2 : ℝ) x, DifferentiableAt ℝ (fun u : ℝ => 1 / Real.log u) t :=
    fun t ht => (mertens_inv_log_hasDeriv (by linarith [ht.1] : 1 < t)).differentiableAt
  have hdf : ContinuousOn (deriv (fun u : ℝ => 1 / Real.log u)) (Icc (2 : ℝ) x) :=
    mertens_inv_log_deriv_continuous (by norm_num : (1 : ℝ) < 2)
  have h := support_abel_error_identity primeThetaWeight
    (f := fun u : ℝ => 1 / Real.log u) (G := fun u => u)
    (a := 2) (b := x) (by norm_num) hx hf (fun _ _ => differentiableAt_id)
    hdf (by simpa using continuousOn_const)
  have hf2 : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  rw [hf2, ← primeCountingReal_window hx] at h
  simp only [deriv_id'', mul_one, ← primeThetaSummatory_eq_cumulative,
    primeThetaSummatory_two] at h
  have hlog2_ne : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have ha2 : (1 / Real.log (2 : ℝ)) * (Real.log (2 : ℝ) - 2) = 1 - 2 / Real.log 2 := by
    field_simp [hlog2_ne]
  have hi : (∫ t in (2 : ℝ)..x,
      deriv (fun u : ℝ => 1 / Real.log u) t * (primeThetaSummatory t - t)) =
      -(∫ t in (2 : ℝ)..x, (primeThetaSummatory t - t) / (t * (Real.log t) ^ 2)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    dsimp only
    rw [(mertens_inv_log_hasDeriv (by linarith [ht.1] : 1 < t)).deriv]
    ring
  rw [ha2, hi] at h
  unfold offsetLogIntegral
  have hbx : (1 / Real.log x) * (primeThetaSummatory x - x) =
      (primeThetaSummatory x - x) / Real.log x := by ring
  linarith

/-- Integration by parts for `Li_2(x) = x / log x - 2 / log 2 + ∫_2^x dt / (log t)^2`. -/
theorem offsetLogIntegral_eq_ibp {x : ℝ} (hx : 2 ≤ x) :
    offsetLogIntegral x =
      x / Real.log x - 2 / Real.log 2 + ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2 := by
  have hd : ∀ t ∈ uIcc (2 : ℝ) x,
      HasDerivAt (fun u : ℝ => u / Real.log u) (1 / Real.log t - 1 / (Real.log t) ^ 2) t := by
    intro t ht
    rw [uIcc_of_le hx] at ht
    have ht1 : 1 < t := by linarith [ht.1]
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlog_ne : Real.log t ≠ 0 := (Real.log_pos ht1).ne'
    convert (hasDerivAt_id t).div (Real.hasDerivAt_log ht0) hlog_ne using 1
    field_simp [ht0, hlog_ne]
    ring
  have hc1 : ContinuousOn (fun t : ℝ => 1 / Real.log t) (uIcc (2 : ℝ) x) := by
    rw [uIcc_of_le hx]
    exact continuousOn_const.div
      (Real.continuousOn_log.mono (fun t ht => by show t ≠ 0; linarith [ht.1]))
      (fun t ht => (Real.log_pos (by linarith [ht.1])).ne')
  have hc2 : ContinuousOn (fun t : ℝ => 1 / (Real.log t) ^ 2) (uIcc (2 : ℝ) x) := by
    rw [uIcc_of_le hx]
    exact continuousOn_const.div
      ((Real.continuousOn_log.mono (fun t ht => by show t ≠ 0; linarith [ht.1])).pow 2)
      (fun t ht => pow_ne_zero 2 (Real.log_pos (by linarith [ht.1])).ne')
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hc1.intervalIntegrable.sub hc2.intervalIntegrable)
  rw [intervalIntegral.integral_sub hc1.intervalIntegrable hc2.intervalIntegrable] at hint
  unfold offsetLogIntegral
  linarith

/-- Elementary upper bound `0 ≤ θ(t) ≤ t * log t` for all `t ≥ 1`. -/
theorem primeThetaSummatory_nonneg_and_le {t : ℝ} (ht : 1 ≤ t) :
    0 ≤ primeThetaSummatory t ∧ primeThetaSummatory t ≤ t * Real.log t := by
  have ht0 : 0 ≤ t := by linarith
  have hnn : 0 ≤ primeThetaSummatory t := by
    unfold primeThetaSummatory
    exact Finset.sum_nonneg (fun p hp =>
      Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le))
  refine ⟨hnn, ?_⟩
  unfold primeThetaSummatory
  have hsub : ((Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime) ⊆ Finset.Ioc 0 ⌊t⌋₊ := by
    intro p hp
    obtain ⟨hr, hpr⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_Ioc.mpr ⟨hpr.pos, by have := Finset.mem_range.mp hr; omega⟩
  calc
    (∑ p ∈ (Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime, Real.log (p : ℝ))
      ≤ ∑ p ∈ (Finset.range (⌊t⌋₊ + 1)).filter Nat.Prime, Real.log t := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hr, hpr⟩ := Finset.mem_filter.mp hp
        have hp_le : (p : ℝ) ≤ (⌊t⌋₊ : ℝ) := by
          exact_mod_cast (show p ≤ ⌊t⌋₊ by have := Finset.mem_range.mp hr; omega)
        exact Real.log_le_log (by exact_mod_cast hpr.pos) (hp_le.trans (Nat.floor_le ht0))
    _ ≤ ∑ _p ∈ Finset.Ioc 0 ⌊t⌋₊, Real.log t :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Real.log_nonneg ht)
    _ = (⌊t⌋₊ : ℝ) * Real.log t := by simp
    _ ≤ t * Real.log t := mul_le_mul_of_nonneg_right (Nat.floor_le ht0) (Real.log_nonneg ht)

private theorem primeTheta_abs_sub_le_global {t : ℝ} (ht : 2 ≤ t) :
    |primeThetaSummatory t - t| ≤ primeThetaLogDecayConstantSharp * t := by
  have hC_ge : (3840 : ℝ) ≤ primeThetaLogDecayConstantSharp := by
    have hlo := primeThetaLogDecayConstant_certified_bounds.2.2.1
    norm_num at hlo
    linarith
  by_cases ht2e : 2 * Real.exp 1 ≤ t
  · have hb := primeThetaSummatory_log_cube_decay_sharp ht2e
    have ht0 : 0 < t := by linarith
    have hL1 : 1 ≤ Real.log (t / 2) := by
      have h : Real.exp 1 ≤ t / 2 := by linarith
      simpa using Real.log_le_log (Real.exp_pos 1) h
    have hcube : 1 ≤ (Real.log (t / 2)) ^ 3 := one_le_pow₀ hL1
    have hdiv : |primeThetaSummatory t - t| / t = |primeThetaSummatory t / t - 1| := by
      symm
      calc
        |primeThetaSummatory t / t - 1| = |(primeThetaSummatory t - t) / t| := by
          rw [sub_div, div_self ht0.ne']
        _ = |primeThetaSummatory t - t| / t := by rw [abs_div, abs_of_pos ht0]
    have hm := (div_le_iff₀ ht0).mp (hdiv.trans_le (hb.trans
      (div_le_self primeThetaLogDecayConstantSharp_pos.le hcube)))
    linarith
  · obtain ⟨hnn, hup⟩ := primeThetaSummatory_nonneg_and_le (by linarith : 1 ≤ t)
    have ht6 : t < 6 := by linarith [Real.exp_one_lt_d9]
    have hl6 : Real.log t ≤ 5 := by
      have h := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < t)
      linarith
    have habs : |primeThetaSummatory t - t| ≤ 5 * t := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    nlinarith

private theorem log_pow5_le_sqrt_sharp {x : ℝ} (hx : (Real.exp 1) ^ 4 ≤ x) :
    (Real.log x) ^ 5 ≤ 3840 * Real.sqrt x := by
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hx1 : 1 < x := by linarith [exp_four_ge_sixteen]
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos hx1
  have hp := Real.pow_div_factorial_le_exp (Real.log x / 2) (by positivity) 5
  rw [Real.exp_half, Real.exp_log hx0, div_pow] at hp
  norm_num [Nat.factorial] at hp
  linarith

private theorem log_pow3_le_sqrt_sharp {x : ℝ} (hx : (Real.exp 1) ^ 4 ≤ x) :
    (Real.log x) ^ 3 ≤ 48 * Real.sqrt x := by
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hx1 : 1 < x := by linarith [exp_four_ge_sixteen]
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos hx1
  have hp := Real.pow_div_factorial_le_exp (Real.log x / 2) (by positivity) 3
  rw [Real.exp_half, Real.exp_log hx0, div_pow] at hp
  norm_num [Nat.factorial] at hp
  linarith

/-- Single-term unconditional explicit bound on `|π(x) - Li_2(x)|` for all `x ≥ e^4`. -/
theorem primeCountingReal_sub_offsetLogIntegral_bound {x : ℝ}
    (hx : (Real.exp 1) ^ 4 ≤ x) :
    |primeCountingReal x - offsetLogIntegral x| ≤
      11590 * primeThetaLogDecayConstantSharp * x / (Real.log x) ^ 4 := by
  have he_lo := exp1CertIv_sound.1
  norm_num [exp1CertIv, ivScale] at he_lo
  have hx2 : 2 ≤ x := by linarith [exp_four_ge_sixteen]
  have hx2e : 2 * Real.exp 1 ≤ x := by
    nlinarith [two_exp_sq_le_exp_four, exp_one_ge_two]
  have hx0 : 0 < x := by linarith
  have hlogx_ge4 : 4 ≤ Real.log x := by
    have h := Real.log_le_log (pow_pos (Real.exp_pos 1) 4) hx
    rwa [Real.log_pow, Real.log_exp, mul_one] at h
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlog2_lo := sharpLogTwo_sound.1
  norm_num [sharpLogTwo, sharpLogEightFifths, sharpLogFiveFourths,
    sharpLogThirtyTwoTwentyFifths, NIV.add, ivScale] at hlog2_lo
  have hlog2_hi := sharpLogTwo_sound.2
  norm_num [sharpLogTwo, sharpLogEightFifths, sharpLogFiveFourths,
    sharpLogThirtyTwoTwentyFifths, NIV.add, ivScale] at hlog2_hi
  have hC_ge : (3840 : ℝ) ≤ primeThetaLogDecayConstantSharp := by
    have hlo := primeThetaLogDecayConstant_certified_bounds.2.2.1
    norm_num at hlo
    linarith
  have hC_pos : 0 < primeThetaLogDecayConstantSharp := by linarith
  have hend : |(primeThetaSummatory x - x) / Real.log x| ≤
      3 * primeThetaLogDecayConstantSharp * x / (Real.log x) ^ 4 := by
    have hb := primeThetaSummatory_log_cube_decay_sharp hx2e
    have hdiv' : |primeThetaSummatory x - x| / x = |primeThetaSummatory x / x - 1| := by
      symm
      calc
        |primeThetaSummatory x / x - 1| = |(primeThetaSummatory x - x) / x| := by
          rw [sub_div, div_self hx0.ne']
        _ = |primeThetaSummatory x - x| / x := by rw [abs_div, abs_of_pos hx0]
    have htheta_x : |primeThetaSummatory x - x| ≤
        primeThetaLogDecayConstantSharp * x / (Real.log (x / 2)) ^ 3 := by
      have hm := (div_le_iff₀ hx0).mp (hdiv'.trans_le hb)
      exact hm.trans_eq (by ring)
    have hlx2 : (3 / 4 : ℝ) * Real.log x ≤ Real.log (x / 2) := by
      rw [Real.log_div hx0.ne' (by norm_num)]
      linarith
    have hcube : ((3 / 4 : ℝ) * Real.log x) ^ 3 ≤ (Real.log (x / 2)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hlx2 3
    rw [abs_div, abs_of_pos hlogx_pos]
    calc
      |primeThetaSummatory x - x| / Real.log x
        ≤ (primeThetaLogDecayConstantSharp * x / (Real.log (x / 2)) ^ 3) / Real.log x :=
          div_le_div_of_nonneg_right htheta_x hlogx_pos.le
      _ ≤ (primeThetaLogDecayConstantSharp * x / ((3 / 4 : ℝ) * Real.log x) ^ 3) / Real.log x :=
          div_le_div_of_nonneg_right
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hcube) hlogx_pos.le
      _ = (64 / 27 : ℝ) * primeThetaLogDecayConstantSharp * x / (Real.log x) ^ 4 := by ring
      _ ≤ 3 * primeThetaLogDecayConstantSharp * x / (Real.log x) ^ 4 := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith
  have hconst_term : 2 / Real.log 2 ≤
      3 * primeThetaLogDecayConstantSharp * x / (Real.log x) ^ 4 := by
    have h2l : 2 / Real.log 2 ≤ 3 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hlog4_x : (Real.log x) ^ 4 ≤ 3840 * x := by
      have h5 := log_pow5_le_sqrt_sharp hx
      have hsq_le : Real.sqrt x ≤ x := by
        have hs1 : 1 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
        have h1 : Real.sqrt x * 1 ≤ Real.sqrt x * Real.sqrt x :=
          mul_le_mul_of_nonneg_left hs1 (Real.sqrt_nonneg x)
        have h2 : Real.sqrt x * Real.sqrt x = x := by rw [← sq, Real.sq_sqrt hx0.le]
        rwa [mul_one, h2] at h1
      have h4_le_5 : (Real.log x) ^ 4 ≤ (Real.log x) ^ 5 := by
        have hm := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ Real.log x by linarith)
          (show 0 ≤ (Real.log x) ^ 4 by positivity)
        linarith [show (Real.log x) ^ 4 * Real.log x = (Real.log x) ^ 5 by ring]
      linarith
    have hfrac_ge : (1 : ℝ) ≤ primeThetaLogDecayConstantSharp * x / (Real.log x) ^ 4 := by
      apply (le_div_iff₀ (by positivity)).mpr
      nlinarith
    calc
      2 / Real.log 2 ≤ 3 := h2l
      _ ≤ 3 * (primeThetaLogDecayConstantSharp * x / (Real.log x) ^ 4) := by linarith
      _ = _ := by ring
  let A : ℝ := 3 * primeThetaLogDecayConstantSharp * Real.sqrt x
  let B : ℝ := 256 * primeThetaLogDecayConstantSharp / (Real.log x) ^ 5
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  have hB_nn : 0 ≤ B := by dsimp [B]; positivity
  have hg_cont : ContinuousOn (fun t : ℝ => A * (1 / t) + B) (uIcc (2 : ℝ) x) := by
    rw [uIcc_of_le hx2]
    exact (continuousOn_const.mul (continuousOn_const.div continuousOn_id (fun t ht => by
      show t ≠ 0; linarith [ht.1]))).add continuousOn_const
  have hint_maj := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (a := (2 : ℝ)) (b := x)
    (f := fun t : ℝ => (primeThetaSummatory t - t) / (t * (Real.log t) ^ 2))
    (g := fun t : ℝ => A * (1 / t) + B)
    (by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [uIoc_of_le hx2] at ht
      have ht2 : 2 ≤ t := ht.1.le
      have ht0 : 0 < t := by linarith
      have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
      have hlogt_ge : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht2
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < t * (Real.log t) ^ 2)]
      by_cases hts : t ≤ Real.sqrt x
      · have hglob := primeTheta_abs_sub_le_global ht2
        have h1 : |primeThetaSummatory t - t| / (t * (Real.log t) ^ 2) ≤
            primeThetaLogDecayConstantSharp / (Real.log 2) ^ 2 := by
          calc
            |primeThetaSummatory t - t| / (t * (Real.log t) ^ 2)
              ≤ (primeThetaLogDecayConstantSharp * t) / (t * (Real.log t) ^ 2) :=
                div_le_div_of_nonneg_right hglob (by positivity)
            _ = primeThetaLogDecayConstantSharp / (Real.log t) ^ 2 := by
                field_simp [ht0.ne', hlogt_pos.ne'] <;> ring
            _ ≤ primeThetaLogDecayConstantSharp / (Real.log 2) ^ 2 :=
                div_le_div_of_nonneg_left hC_pos.le (by positivity)
                  (pow_le_pow_left₀ (by linarith) hlogt_ge 2)
        have h2 : primeThetaLogDecayConstantSharp / (Real.log 2) ^ 2 ≤
            3 * primeThetaLogDecayConstantSharp := by
          apply (div_le_iff₀ (by positivity)).mpr
          have hsmall : (1 : ℝ) ≤ 3 * (Real.log 2) ^ 2 := by nlinarith
          have hm := mul_le_mul_of_nonneg_left hsmall hC_pos.le
          nlinarith only [hm]
        have h3 : 3 * primeThetaLogDecayConstantSharp ≤ A * (1 / t) := by
          dsimp [A]
          have hrat : 1 ≤ Real.sqrt x / t := (le_div_iff₀ ht0).mpr (by simpa using hts)
          convert mul_le_mul_of_nonneg_left hrat
            (show 0 ≤ 3 * primeThetaLogDecayConstantSharp by positivity) using 1 <;> ring
        linarith
      · have hgt : Real.sqrt x < t := not_le.mp hts
        have hsq_ge2e : 2 * Real.exp 1 ≤ Real.sqrt x :=
          Real.le_sqrt_of_sq_le (two_exp_sq_le_exp_four.trans hx)
        have ht2e : 2 * Real.exp 1 ≤ t := hsq_ge2e.trans hgt.le
        have hb := primeThetaSummatory_log_cube_decay_sharp ht2e
        have hdiv' : |primeThetaSummatory t - t| / t = |primeThetaSummatory t / t - 1| := by
          symm
          calc
            |primeThetaSummatory t / t - 1| = |(primeThetaSummatory t - t) / t| := by
              rw [sub_div, div_self ht0.ne']
            _ = |primeThetaSummatory t - t| / t := by rw [abs_div, abs_of_pos ht0]
        have htheta_t : |primeThetaSummatory t - t| / t ≤
            primeThetaLogDecayConstantSharp / (Real.log (t / 2)) ^ 3 :=
          hdiv'.trans_le hb
        have hlt_half : Real.log x / 2 ≤ Real.log t := by
          rw [← Real.log_sqrt hx0.le]
          exact Real.log_le_log (Real.sqrt_pos.mpr hx0) hgt.le
        have hlt2 : Real.log x / 4 ≤ Real.log (t / 2) := by
          rw [Real.log_div ht0.ne' (by norm_num)]
          linarith
        have hlt2_pos : 0 < Real.log (t / 2) := by linarith
        have hden_ge : (Real.log x / 4) ^ 3 * (Real.log x / 2) ^ 2 ≤
            (Real.log (t / 2)) ^ 3 * (Real.log t) ^ 2 :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hlt2 3)
            (pow_le_pow_left₀ (by positivity) hlt_half 2) (by positivity) (by positivity)
        have hmain : |primeThetaSummatory t - t| / (t * (Real.log t) ^ 2) ≤ B := by
          rw [show |primeThetaSummatory t - t| / (t * (Real.log t) ^ 2) =
              (|primeThetaSummatory t - t| / t) / (Real.log t) ^ 2 by ring]
          calc
            (|primeThetaSummatory t - t| / t) / (Real.log t) ^ 2
              ≤ (primeThetaLogDecayConstantSharp / (Real.log (t / 2)) ^ 3) / (Real.log t) ^ 2 :=
                div_le_div_of_nonneg_right htheta_t (by positivity)
            _ = primeThetaLogDecayConstantSharp / ((Real.log (t / 2)) ^ 3 * (Real.log t) ^ 2) :=
                div_div _ _ _
            _ ≤ primeThetaLogDecayConstantSharp / ((Real.log x / 4) ^ 3 * (Real.log x / 2) ^ 2) :=
                div_le_div_of_nonneg_left hC_pos.le (by positivity) hden_ge
            _ = B := by dsimp [B]; ring
        have hA1t : 0 ≤ A * (1 / t) := by positivity
        linarith)
    hg_cont.intervalIntegrable
  have hinv_int : (∫ t in (2 : ℝ)..x, 1 / t) = Real.log x - Real.log 2 := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => by
        rw [Set.uIcc_of_le hx2] at ht
        simpa only [one_div] using Real.hasDerivAt_log (by linarith [ht.1] : t ≠ 0))
      ((continuousOn_const.div continuousOn_id (fun t ht => by
        rw [Set.uIcc_of_le hx2] at ht; show t ≠ 0; linarith [ht.1])).intervalIntegrable)
  have hcA : IntervalIntegrable (fun t : ℝ => A * (1 / t)) volume 2 x :=
    (continuousOn_const.mul (continuousOn_const.div continuousOn_id (fun t ht => by
      rw [Set.uIcc_of_le hx2] at ht; show t ≠ 0; linarith [ht.1]))).intervalIntegrable
  rw [Real.norm_eq_abs, intervalIntegral.integral_add hcA intervalIntegrable_const,
    intervalIntegral.integral_const_mul, hinv_int, intervalIntegral.integral_const,
    smul_eq_mul, abs_of_nonneg (add_nonneg (mul_nonneg hA_nn (by linarith))
      (mul_nonneg (by linarith) hB_nn))] at hint_maj
  have hA_part : A * (Real.log x - Real.log 2) ≤
      11520 * primeThetaLogDecayConstantSharp * x / (Real.log x) ^ 4 := by
    dsimp [A]
    have hm1 : 3 * primeThetaLogDecayConstantSharp * Real.sqrt x * (Real.log x - Real.log 2) ≤
        3 * primeThetaLogDecayConstantSharp * Real.sqrt x * Real.log x :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    apply hm1.trans
    apply (le_div_iff₀ (by positivity)).mpr
    have hp5 := log_pow5_le_sqrt_sharp hx
    have hsq_x : Real.sqrt x * Real.sqrt x = x := by rw [← sq, Real.sq_sqrt hx0.le]
    have hmul_sq := mul_le_mul_of_nonneg_left hp5
      (show 0 ≤ 3 * primeThetaLogDecayConstantSharp * Real.sqrt x by positivity)
    calc
      3 * primeThetaLogDecayConstantSharp * Real.sqrt x * Real.log x * (Real.log x) ^ 4
        = 3 * primeThetaLogDecayConstantSharp * Real.sqrt x * (Real.log x) ^ 5 := by ring
      _ ≤ 3 * primeThetaLogDecayConstantSharp * Real.sqrt x * (3840 * Real.sqrt x) := hmul_sq
      _ = 11520 * primeThetaLogDecayConstantSharp * (Real.sqrt x * Real.sqrt x) := by ring
      _ = 11520 * primeThetaLogDecayConstantSharp * x := by rw [hsq_x]
  have hB_part : (x - 2) * B ≤ 64 * primeThetaLogDecayConstantSharp * x / (Real.log x) ^ 4 := by
    dsimp [B]
    have h1 : (x - 2) * (256 * primeThetaLogDecayConstantSharp / (Real.log x) ^ 5) ≤
        x * (256 * primeThetaLogDecayConstantSharp / (Real.log x) ^ 5) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    apply h1.trans
    have h45 : 4 * (Real.log x) ^ 4 ≤ (Real.log x) ^ 5 := by
      have hm := mul_le_mul_of_nonneg_right hlogx_ge4 (show 0 ≤ (Real.log x) ^ 4 by positivity)
      linarith [show Real.log x * (Real.log x) ^ 4 = (Real.log x) ^ 5 by ring]
    calc
      x * (256 * primeThetaLogDecayConstantSharp / (Real.log x) ^ 5)
        = (256 * primeThetaLogDecayConstantSharp * x) / (Real.log x) ^ 5 := by ring
      _ ≤ (256 * primeThetaLogDecayConstantSharp * x) / (4 * (Real.log x) ^ 4) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h45
      _ = 64 * primeThetaLogDecayConstantSharp * x / (Real.log x) ^ 4 := by ring
  rw [primeCountingReal_sub_offsetLogIntegral_identity hx2]
  have htri1 := abs_add_le ((primeThetaSummatory x - x) / Real.log x + 2 / Real.log 2)
    (∫ t in (2 : ℝ)..x, (primeThetaSummatory t - t) / (t * (Real.log t) ^ 2))
  have htri2 := abs_add_le ((primeThetaSummatory x - x) / Real.log x) (2 / Real.log 2)
  rw [abs_of_pos (by positivity : 0 < 2 / Real.log 2)] at htri2
  have hsum_all :
      3 * primeThetaLogDecayConstantSharp * x / (Real.log x) ^ 4 +
      3 * primeThetaLogDecayConstantSharp * x / (Real.log x) ^ 4 +
      (11520 * primeThetaLogDecayConstantSharp * x / (Real.log x) ^ 4 +
       64 * primeThetaLogDecayConstantSharp * x / (Real.log x) ^ 4) =
      11590 * primeThetaLogDecayConstantSharp * x / (Real.log x) ^ 4 := by ring
  linarith

/-- Explicit bound on the difference `|Li_2(x) - x / log x|` for all `x ≥ e^4`. -/
theorem offsetLogIntegral_sub_x_div_log_bound {x : ℝ} (hx : (Real.exp 1) ^ 4 ≤ x) :
    |offsetLogIntegral x - x / Real.log x| ≤ 160 * x / (Real.log x) ^ 2 := by
  have he_lo := exp1CertIv_sound.1
  norm_num [exp1CertIv, ivScale] at he_lo
  have hx2 : 2 ≤ x := by linarith [exp_four_ge_sixteen]
  have hx0 : 0 < x := by linarith
  have hlogx_ge4 : 4 ≤ Real.log x := by
    have h := Real.log_le_log (pow_pos (Real.exp_pos 1) 4) hx
    rwa [Real.log_pow, Real.log_exp, mul_one] at h
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlog2_lo := sharpLogTwo_sound.1
  norm_num [sharpLogTwo, sharpLogEightFifths, sharpLogFiveFourths,
    sharpLogThirtyTwoTwentyFifths, NIV.add, ivScale] at hlog2_lo
  have hibp := offsetLogIntegral_eq_ibp hx2
  have hg_cont : ContinuousOn (fun t : ℝ => 3 * Real.sqrt x * (1 / t) + 4 / (Real.log x) ^ 2)
      (uIcc (2 : ℝ) x) := by
    rw [uIcc_of_le hx2]
    exact (continuousOn_const.mul (continuousOn_const.div continuousOn_id (fun t ht => by
      show t ≠ 0; linarith [ht.1]))).add continuousOn_const
  have hint2 := intervalIntegral.norm_integral_le_of_norm_le (μ := volume)
    (a := (2 : ℝ)) (b := x) (f := fun t : ℝ => 1 / (Real.log t) ^ 2)
    (g := fun t : ℝ => 3 * Real.sqrt x * (1 / t) + 4 / (Real.log x) ^ 2)
    (by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [uIoc_of_le hx2] at ht
      have ht2 : 2 ≤ t := ht.1.le
      have ht0 : 0 < t := by linarith
      have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
      have hlt2 : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht2
      rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < 1 / (Real.log t) ^ 2)]
      by_cases hts : t ≤ Real.sqrt x
      · have h1 : 1 / (Real.log t) ^ 2 ≤ 1 / (Real.log 2) ^ 2 :=
          div_le_div_of_nonneg_left zero_le_one (by positivity)
            (pow_le_pow_left₀ (by linarith) hlt2 2)
        have h2 : 1 / (Real.log 2) ^ 2 ≤ 3 :=
          (div_le_iff₀ (by positivity)).mpr (by nlinarith)
        have h3 : (3 : ℝ) ≤ 3 * Real.sqrt x * (1 / t) := by
          have hr : 1 ≤ Real.sqrt x / t := (le_div_iff₀ ht0).mpr (by simpa using hts)
          have heq : 3 * Real.sqrt x * (1 / t) = 3 * (Real.sqrt x / t) := by ring
          linarith
        have h4 : 0 ≤ 4 / (Real.log x) ^ 2 := by positivity
        linarith
      · have hgt : Real.sqrt x < t := not_le.mp hts
        have hlt_half : Real.log x / 2 ≤ Real.log t := by
          rw [← Real.log_sqrt hx0.le]
          exact Real.log_le_log (Real.sqrt_pos.mpr hx0) hgt.le
        have hsq : (Real.log x / 2) ^ 2 ≤ (Real.log t) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlt_half 2
        have hmain : 1 / (Real.log t) ^ 2 ≤ 4 / (Real.log x) ^ 2 := by
          calc
            1 / (Real.log t) ^ 2 ≤ 1 / (Real.log x / 2) ^ 2 :=
              div_le_div_of_nonneg_left zero_le_one (by positivity) hsq
            _ = 4 / (Real.log x) ^ 2 := by ring
        have hpos1 : 0 ≤ 3 * Real.sqrt x * (1 / t) := by positivity
        linarith)
    hg_cont.intervalIntegrable
  have hinv_int : (∫ t in (2 : ℝ)..x, 1 / t) = Real.log x - Real.log 2 := by
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => by
        rw [Set.uIcc_of_le hx2] at ht
        simpa only [one_div] using Real.hasDerivAt_log (by linarith [ht.1] : t ≠ 0))
      ((continuousOn_const.div continuousOn_id (fun t ht => by
        rw [Set.uIcc_of_le hx2] at ht; show t ≠ 0; linarith [ht.1])).intervalIntegrable)
  have hcA2 : IntervalIntegrable (fun t : ℝ => 3 * Real.sqrt x * (1 / t)) volume 2 x :=
    (continuousOn_const.mul (continuousOn_const.div continuousOn_id (fun t ht => by
      rw [Set.uIcc_of_le hx2] at ht; show t ≠ 0; linarith [ht.1]))).intervalIntegrable
  have hmajorant_nonneg : 0 ≤
      3 * Real.sqrt x * (Real.log x - Real.log 2) + (x - 2) * (4 / (Real.log x) ^ 2) :=
    add_nonneg
      (mul_nonneg (by positivity) (sub_nonneg.mpr (Real.log_le_log (by norm_num) hx2)))
      (mul_nonneg (sub_nonneg.mpr hx2) (by positivity))
  rw [Real.norm_eq_abs, intervalIntegral.integral_add hcA2 intervalIntegrable_const,
    intervalIntegral.integral_const_mul, hinv_int, intervalIntegral.integral_const,
    smul_eq_mul, abs_of_nonneg hmajorant_nonneg] at hint2
  have hconst_part : 2 / Real.log 2 ≤ 12 * x / (Real.log x) ^ 2 := by
    have h2l : 2 / Real.log 2 ≤ 3 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hl_half : Real.log (Real.sqrt x) ≤ Real.sqrt x := by
      have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx0)
      linarith
    rw [Real.log_sqrt hx0.le] at hl_half
    have hl2 : Real.log x ≤ 2 * Real.sqrt x := by linarith
    have hsq4 : (Real.log x) ^ 2 ≤ 4 * x := by
      have hp := pow_le_pow_left₀ hlogx_pos.le hl2 2
      rwa [mul_pow, Real.sq_sqrt hx0.le, show (2 : ℝ) ^ 2 = 4 by norm_num] at hp
    have h3_le : (3 : ℝ) ≤ 12 * x / (Real.log x) ^ 2 :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hA2_part : 3 * Real.sqrt x * (Real.log x - Real.log 2) ≤ 144 * x / (Real.log x) ^ 2 := by
    have hm1 : 3 * Real.sqrt x * (Real.log x - Real.log 2) ≤ 3 * Real.sqrt x * Real.log x :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    apply hm1.trans
    apply (le_div_iff₀ (by positivity)).mpr
    have hp3 := log_pow3_le_sqrt_sharp hx
    have hsq_x : Real.sqrt x * Real.sqrt x = x := by rw [← sq, Real.sq_sqrt hx0.le]
    have hmul := mul_le_mul_of_nonneg_left hp3 (show 0 ≤ 3 * Real.sqrt x by positivity)
    calc
      3 * Real.sqrt x * Real.log x * (Real.log x) ^ 2
        = 3 * Real.sqrt x * (Real.log x) ^ 3 := by ring
      _ ≤ 3 * Real.sqrt x * (48 * Real.sqrt x) := hmul
      _ = 144 * (Real.sqrt x * Real.sqrt x) := by ring
      _ = 144 * x := by rw [hsq_x]
  have hB2_part : (x - 2) * (4 / (Real.log x) ^ 2) ≤ 4 * x / (Real.log x) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right (show x - 2 ≤ x by linarith)
      (show 0 ≤ 4 / (Real.log x) ^ 2 by positivity)
    exact hm.trans_eq (by ring)
  rw [hibp, show x / Real.log x - 2 / Real.log 2 + (∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2) -
      x / Real.log x = -(2 / Real.log 2) + ∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2 by ring]
  have htri := (abs_add_le (-(2 / Real.log 2)) (∫ t in (2 : ℝ)..x, 1 / (Real.log t) ^ 2)).trans
    (add_le_add_left hint2 _)
  rw [abs_neg, abs_of_pos (by positivity : 0 < 2 / Real.log 2)] at htri
  have hsum : 12 * x / (Real.log x) ^ 2 + (144 * x / (Real.log x) ^ 2 + 4 * x / (Real.log x) ^ 2) =
      160 * x / (Real.log x) ^ 2 := by ring
  linarith

/-- Explicit quantitative Prime Number Theorem for `π(x)` relative to `x / log x`. -/
theorem primeCountingReal_pnt_explicit {x : ℝ} (hx : (Real.exp 1) ^ 4 ≤ x) :
    |primeCountingReal x * Real.log x / x - 1| ≤
      160 / Real.log x + 11590 * primeThetaLogDecayConstantSharp / (Real.log x) ^ 3 := by
  have he_lo := exp1CertIv_sound.1
  norm_num [exp1CertIv, ivScale] at he_lo
  have hx0 : 0 < x := by linarith [exp_four_ge_sixteen]
  have hlogx_ge4 : 4 ≤ Real.log x := by
    have h := Real.log_le_log (pow_pos (Real.exp_pos 1) 4) hx
    rwa [Real.log_pow, Real.log_exp, mul_one] at h
  have hlogx_pos : 0 < Real.log x := by linarith
  have h1 := primeCountingReal_sub_offsetLogIntegral_bound hx
  have h2 := offsetLogIntegral_sub_x_div_log_bound hx
  have hsum : |primeCountingReal x - x / Real.log x| ≤
      160 * x / (Real.log x) ^ 2 +
        11590 * primeThetaLogDecayConstantSharp * x / (Real.log x) ^ 4 := by
    rw [show primeCountingReal x - x / Real.log x =
        (primeCountingReal x - offsetLogIntegral x) +
        (offsetLogIntegral x - x / Real.log x) by ring]
    exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  have hmul := mul_le_mul_of_nonneg_right hsum (div_pos hlogx_pos hx0).le
  have hlhs : |primeCountingReal x - x / Real.log x| * (Real.log x / x) =
      |primeCountingReal x * Real.log x / x - 1| := by
    rw [← abs_of_pos (div_pos hlogx_pos hx0), ← abs_mul]
    congr 1
    field_simp [hx0.ne', hlogx_pos.ne'] <;> ring
  have hrhs : (160 * x / (Real.log x) ^ 2 +
      11590 * primeThetaLogDecayConstantSharp * x / (Real.log x) ^ 4) * (Real.log x / x) =
      160 / Real.log x + 11590 * primeThetaLogDecayConstantSharp / (Real.log x) ^ 3 := by
    field_simp [hx0.ne', hlogx_pos.ne'] <;> ring
  rwa [hlhs, hrhs] at hmul

/-- Classical Prime Number Theorem: `lim_{x -> ∞} π(x) * log x / x = 1`. -/
theorem primeCountingReal_asymptotic :
    Tendsto (fun x : ℝ => primeCountingReal x * Real.log x / x) atTop (𝓝 1) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let K : ℝ := 160 + 11590 * primeThetaLogDecayConstantSharp + 1
  let M : ℝ := max ((Real.exp 1) ^ 4) (Real.exp (K / ε))
  filter_upwards [eventually_ge_atTop M] with x hxM
  have hx4 : (Real.exp 1) ^ 4 ≤ x := (le_max_left _ _).trans hxM
  have hxK : Real.exp (K / ε) ≤ x := (le_max_right _ _).trans hxM
  have hlogx_ge4 : 4 ≤ Real.log x := by
    have h := Real.log_le_log (pow_pos (Real.exp_pos 1) 4) hx4
    rwa [Real.log_pow, Real.log_exp, mul_one] at h
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlogK : K / ε ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos (K / ε)) hxK
    rwa [Real.log_exp] at h
  have hC_pos := primeThetaLogDecayConstantSharp_pos
  have hcube_ge : Real.log x ≤ (Real.log x) ^ 3 := by
    have hsq1 : 1 ≤ (Real.log x) ^ 2 := by nlinarith
    have hm := mul_le_mul_of_nonneg_left hsq1 hlogx_pos.le
    linarith [show Real.log x * (Real.log x) ^ 2 = (Real.log x) ^ 3 by ring]
  have hterm2 : 11590 * primeThetaLogDecayConstantSharp / (Real.log x) ^ 3 ≤
      11590 * primeThetaLogDecayConstantSharp / Real.log x :=
    div_le_div_of_nonneg_left (by positivity) hlogx_pos hcube_ge
  have hpnt := primeCountingReal_pnt_explicit hx4
  have hlt_eps : (160 + 11590 * primeThetaLogDecayConstantSharp) / Real.log x < ε := by
    apply (div_lt_iff₀ hlogx_pos).mpr
    have hm := (div_le_iff₀ hε).mp hlogK
    dsimp [K] at hm
    linarith
  rw [Real.dist_eq]
  calc
    |primeCountingReal x * Real.log x / x - 1|
      ≤ 160 / Real.log x + 11590 * primeThetaLogDecayConstantSharp / (Real.log x) ^ 3 := hpnt
    _ ≤ 160 / Real.log x + 11590 * primeThetaLogDecayConstantSharp / Real.log x :=
        add_le_add_left hterm2 _
    _ = (160 + 11590 * primeThetaLogDecayConstantSharp) / Real.log x := by ring
    _ < ε := hlt_eps

end
end JacobsthalFormal

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The logarithmic weight and exact integrals in Proposition 4.4.
These are analytic identities, independent of any prime-sum or sieve estimate.
The weight vanishes at the upper endpoint, so positivity there is non-strict. -/
namespace Oppermann

noncomputable def betaWeight (A k L b : ℝ) : ℝ := (1 - k * b) / ((A - b) * L)

noncomputable def betaKernel (A k b : ℝ) : ℝ := (1 - k * b) / (b * (A - b))

noncomputable def betaPrimitive (A k b : ℝ) : ℝ :=
  (Real.log b + (A * k - 1) * Real.log (A - b)) / A

theorem hasDerivAt_betaWeight {A k L b : ℝ} (hb : b < A) (hL : 0 < L) :
    HasDerivAt (betaWeight A k L) ((1 - k * A) / ((A - b)^2 * L)) b := by
  have h := ((hasDerivAt_const b 1).sub ((hasDerivAt_id b).const_mul k)).div
    (((hasDerivAt_const b A).sub (hasDerivAt_id b)).mul_const L)
    (mul_ne_zero (sub_pos.mpr hb).ne' hL.ne')
  convert h using 1
  dsimp [betaWeight]
  field_simp [(sub_pos.mpr hb).ne', hL.ne']
  ring

theorem strictAntiOn_betaWeight {A k L : ℝ} (hkA : 1 < k * A) (hL : 0 < L) :
    StrictAntiOn (betaWeight A k L) (Set.Iio A) := by
  apply strictAntiOn_of_deriv_neg (convex_Iio A)
  · intro b hb
    exact (hasDerivAt_betaWeight hb hL).continuousAt.continuousWithinAt
  · intro b hb
    have hbA : b ∈ Set.Iio A := interior_subset hb
    rw [(hasDerivAt_betaWeight hbA hL).deriv]
    exact div_neg_of_neg_of_pos (by linarith)
      (mul_pos (sq_pos_of_pos (sub_pos.mpr hbA)) hL)

theorem betaWeight_nonneg {A k L b : ℝ} (hk : 0 < k) (hL : 0 < L)
    (hA : 1 / k < A) (hb : b ≤ 1 / k) : 0 ≤ betaWeight A k L b := by
  have hkb : k * b ≤ 1 := by
    have := (le_div_iff₀ hk).mp hb
    nlinarith
  exact div_nonneg (by linarith) (mul_pos (sub_pos.mpr (hb.trans_lt hA)) hL).le

theorem betaWeight_pos {A k L b : ℝ} (hk : 0 < k) (hL : 0 < L)
    (hA : 1 / k < A) (hb : b < 1 / k) : 0 < betaWeight A k L b := by
  have hkb : k * b < 1 := by
    have := (lt_div_iff₀ hk).mp hb
    nlinarith
  exact div_pos (by linarith) (mul_pos (sub_pos.mpr (hb.trans hA)) hL)

theorem betaWeight_upper_endpoint {A k L : ℝ} (hk : k ≠ 0) :
    betaWeight A k L (1 / k) = 0 := by
  simp [betaWeight, hk]

theorem hasDerivAt_betaPrimitive {A k b : ℝ} (hA : A ≠ 0)
    (hb : 0 < b) (hbA : b < A) :
    HasDerivAt (betaPrimitive A k) (betaKernel A k b) b := by
  have h := ((Real.hasDerivAt_log hb.ne').add
    ((((hasDerivAt_const b A).sub (hasDerivAt_id b)).log
      (sub_pos.mpr hbA).ne').const_mul (A * k - 1))).div_const A
  convert h using 1
  dsimp [betaPrimitive, betaKernel]
  field_simp [hb.ne', (sub_pos.mpr hbA).ne', hA]
  ring

theorem continuousOn_betaKernel {A k l u : ℝ} (hl : 0 < l) (hu : u < A) :
    ContinuousOn (betaKernel A k) (Set.Icc l u) := by
  apply ContinuousOn.div
    ((continuousOn_const).sub (continuousOn_const.mul continuousOn_id))
    (continuousOn_id.mul (continuousOn_const.sub continuousOn_id))
  intro b hb
  exact mul_ne_zero (hl.trans_le hb.1).ne' (sub_pos.mpr (hb.2.trans_lt hu)).ne'

/-- Exact partial-fraction integral, with all poles excluded by interval hypotheses. -/
theorem integral_betaKernel {A k l u : ℝ} (hl : 0 < l) (hlu : l ≤ u) (hu : u < A) :
    (∫ b in l..u, betaKernel A k b) =
      (Real.log (u / l) + (A * k - 1) * Real.log ((A - u) / (A - l))) / A := by
  have hA : A ≠ 0 := (hl.trans_le hlu |>.trans hu).ne'
  have hderiv : ∀ b ∈ Set.uIcc l u,
      HasDerivAt (betaPrimitive A k) (betaKernel A k b) b := by
    rw [Set.uIcc_of_le hlu]
    intro b hb
    exact hasDerivAt_betaPrimitive hA (hl.trans_le hb.1) (hb.2.trans_lt hu)
  have hint : IntervalIntegrable (betaKernel A k) MeasureTheory.volume l u :=
    (continuousOn_betaKernel (k := k) hl hu).intervalIntegrable_of_Icc hlu
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  rw [Real.log_div (hl.trans_le hlu).ne' hl.ne',
    Real.log_div (sub_pos.mpr hu).ne' (sub_pos.mpr (hlu.trans_lt hu)).ne']
  dsimp [betaPrimitive]
  ring

noncomputable def logRatio (X t : ℝ) : ℝ := Real.log t / Real.log X

noncomputable def upperSieveWeight (X A k t : ℝ) : ℝ :=
  (1 - Real.log t / Real.log (X ^ (1 / k))) / Real.log (X ^ A / t)

noncomputable def logKernel (X A k t : ℝ) : ℝ :=
  betaKernel A k (logRatio X t) / (t * (Real.log X)^2)

theorem logRatio_rpow {X b : ℝ} (hX : 1 < X) : logRatio X (X ^ b) = b := by
  have hlog := (Real.log_pos hX).ne'
  simp [logRatio, Real.log_rpow (by linarith : 0 < X), hlog]

theorem logRatio_mem_Icc {X l u t : ℝ} (hX : 1 < X)
    (ht : t ∈ Set.Icc (X ^ l) (X ^ u)) : logRatio X t ∈ Set.Icc l u := by
  have hXpos : 0 < X := by linarith
  have hlog : 0 < Real.log X := Real.log_pos hX
  have htpos := (Real.rpow_pos_of_pos hXpos l).trans_le ht.1
  have hlo := Real.log_le_log (Real.rpow_pos_of_pos hXpos l) ht.1
  have hhi := Real.log_le_log htpos ht.2
  rw [Real.log_rpow hXpos] at hlo hhi
  exact ⟨(le_div_iff₀ hlog).mpr hlo, (div_le_iff₀ hlog).mpr hhi⟩

theorem strictMonoOn_logRatio {X : ℝ} (hX : 1 < X) :
    StrictMonoOn (logRatio X) (Set.Ioi 0) := by
  intro t ht u _ htu
  exact (div_lt_div_iff_of_pos_right (Real.log_pos hX)).mpr (Real.log_lt_log ht htu)

theorem upperSieveWeight_eq_betaWeight {X A k t : ℝ}
    (hX : 1 < X) (_hk : k ≠ 0) (ht : 0 < t) :
    upperSieveWeight X A k t = betaWeight A k (Real.log X) (logRatio X t) := by
  have hXpos : 0 < X := by linarith
  dsimp [upperSieveWeight, betaWeight, logRatio]
  rw [Real.log_rpow hXpos, Real.log_div (Real.rpow_pos_of_pos hXpos A).ne' ht.ne',
    Real.log_rpow hXpos]
  congr 1 <;> field_simp [(Real.log_pos hX).ne']
  ring

/-- An explicit continuous derivative on the domain of the sieve weight. -/
noncomputable def upperSieveWeightDeriv (X A k t : ℝ) : ℝ :=
  (1 - k*A) / ((A - logRatio X t)^2 * Real.log X) * (t⁻¹ / Real.log X)

theorem hasDerivAt_upperSieveWeight {X A k t : ℝ}
    (hX : 1 < X) (hk : k ≠ 0) (ht : 0 < t) (hbA : logRatio X t < A) :
    HasDerivAt (upperSieveWeight X A k) (upperSieveWeightDeriv X A k t) t := by
  have hb := hasDerivAt_betaWeight (k := k) hbA (Real.log_pos hX)
  have hl : HasDerivAt (logRatio X) (t⁻¹ / Real.log X) t :=
    (Real.hasDerivAt_log ht.ne').div_const (Real.log X)
  apply (hb.comp t hl).congr_of_eventuallyEq
  filter_upwards [eventually_gt_nhds ht] with u hu
  exact upperSieveWeight_eq_betaWeight hX hk hu

theorem continuousOn_upperSieveWeightDeriv {X A k l u : ℝ}
    (hX : 1 < X) (hu : u < A) :
    ContinuousOn (upperSieveWeightDeriv X A k) (Set.Icc (X ^ l) (X ^ u)) := by
  have hXpos : 0 < X := by linarith
  have htpos : ∀ t ∈ Set.Icc (X ^ l) (X ^ u), 0 < t :=
    fun t ht => (Real.rpow_pos_of_pos hXpos l).trans_le ht.1
  have hc : ContinuousOn (logRatio X) (Set.Icc (X ^ l) (X ^ u)) := by
    intro t ht
    exact ((Real.continuousAt_log (htpos t ht).ne').div_const _).continuousWithinAt
  have hden : ∀ t ∈ Set.Icc (X ^ l) (X ^ u),
      (A - logRatio X t)^2 * Real.log X ≠ 0 := by
    intro t ht
    exact mul_ne_zero (pow_ne_zero _ (sub_pos.mpr ((logRatio_mem_Icc hX ht).2.trans_lt hu)).ne')
      (Real.log_pos hX).ne'
  exact (continuousOn_const.div (((continuousOn_const.sub hc).pow 2).mul continuousOn_const) hden).mul
    ((continuousOn_id.inv₀ (fun t ht => (htpos t ht).ne')).div_const _)

theorem upperSieveWeight_nonneg {X A k t : ℝ}
    (hX : 1 < X) (hk : 0 < k) (hA : 1 / k < A)
    (ht : 0 < t) (htu : t ≤ X ^ (1 / k)) : 0 ≤ upperSieveWeight X A k t := by
  rw [upperSieveWeight_eq_betaWeight hX hk.ne' ht]
  apply betaWeight_nonneg hk (Real.log_pos hX) hA
  have hh := Real.log_le_log ht htu
  rw [Real.log_rpow (by linarith : 0 < X)] at hh
  exact (div_le_iff₀ (Real.log_pos hX)).mpr hh

theorem upperSieveWeight_pos {X A k t : ℝ}
    (hX : 1 < X) (hk : 0 < k) (hA : 1 / k < A)
    (ht : 0 < t) (htu : t < X ^ (1 / k)) : 0 < upperSieveWeight X A k t := by
  rw [upperSieveWeight_eq_betaWeight hX hk.ne' ht]
  apply betaWeight_pos hk (Real.log_pos hX) hA
  have hh := Real.log_lt_log ht htu
  rw [Real.log_rpow (by linarith : 0 < X)] at hh
  exact (div_lt_iff₀ (Real.log_pos hX)).mpr hh

theorem upperSieveWeight_upper_endpoint {X A k : ℝ}
    (hX : 1 < X) (hk : k ≠ 0) : upperSieveWeight X A k (X ^ (1 / k)) = 0 := by
  rw [upperSieveWeight_eq_betaWeight hX hk (Real.rpow_pos_of_pos (by linarith) _),
    logRatio_rpow hX, betaWeight_upper_endpoint hk]

theorem strictAntiOn_upperSieveWeight {X A k l : ℝ}
    (hX : 1 < X) (hk : 0 < k) (hA : 1 / k < A) :
    StrictAntiOn (upperSieveWeight X A k) (Set.Icc (X ^ l) (X ^ (1 / k))) := by
  have hXpos : 0 < X := by linarith
  have hkA : 1 < k * A := by
    have := (div_lt_iff₀ hk).mp hA
    nlinarith
  intro t ht u hu htu
  have htpos := (Real.rpow_pos_of_pos hXpos l).trans_le ht.1
  have hupos := (Real.rpow_pos_of_pos hXpos l).trans_le hu.1
  rw [upperSieveWeight_eq_betaWeight hX hk.ne' htpos,
    upperSieveWeight_eq_betaWeight hX hk.ne' hupos]
  exact strictAntiOn_betaWeight hkA (Real.log_pos hX)
    ((logRatio_mem_Icc hX ht).2.trans_lt hA)
    ((logRatio_mem_Icc hX hu).2.trans_lt hA)
    (strictMonoOn_logRatio hX htpos hupos htu)

theorem upperSieveWeight_lower_endpoint {X A k l : ℝ}
    (hX : 1 < X) (hk : k ≠ 0) :
    upperSieveWeight X A k (X ^ l) = (1 - k * l) / ((A - l) * Real.log X) := by
  rw [upperSieveWeight_eq_betaWeight hX hk (Real.rpow_pos_of_pos (by linarith) _),
    logRatio_rpow hX]
  rfl

theorem upperSieveWeight_div_eq_logKernel {X A k t : ℝ}
    (hX : 1 < X) (hk : k ≠ 0) (ht : 0 < t)
    (hb : 0 < logRatio X t) (hbA : logRatio X t < A) :
    upperSieveWeight X A k t / (t * Real.log t) = logKernel X A k t := by
  rw [upperSieveWeight_eq_betaWeight hX hk ht]
  have hlog := (Real.log_pos hX).ne'
  have he : Real.log t = logRatio X t * Real.log X := by
    simp [logRatio, hlog]
  have hsub := (sub_pos.mpr hbA).ne'
  dsimp only [betaWeight, logKernel, betaKernel]
  rw [he]
  field_simp [hlog, hb.ne', ht.ne', hsub]
  left
  ring

theorem hasDerivAt_logPrimitive {X A k t : ℝ}
    (_hX : 1 < X) (ht : 0 < t)
    (hb : 0 < logRatio X t) (hbA : logRatio X t < A) :
    HasDerivAt (fun t => betaPrimitive A k (logRatio X t) / Real.log X)
      (logKernel X A k t) t := by
  have hp := hasDerivAt_betaPrimitive (k := k) (hb.trans hbA).ne' hb hbA
  have hl : HasDerivAt (logRatio X) (t⁻¹ / Real.log X) t :=
    (Real.hasDerivAt_log ht.ne').div_const (Real.log X)
  convert (hp.comp t hl).div_const (Real.log X) using 1
  dsimp [logKernel]
  ring

theorem continuousOn_logKernel {X A k l u : ℝ}
    (hX : 1 < X) (hl : 0 < l) (hu : u < A) :
    ContinuousOn (logKernel X A k) (Set.Icc (X ^ l) (X ^ u)) := by
  have hXpos : 0 < X := by linarith
  have htpos : ∀ t ∈ Set.Icc (X ^ l) (X ^ u), 0 < t :=
    fun t ht => (Real.rpow_pos_of_pos hXpos l).trans_le ht.1
  have hc : ContinuousOn (logRatio X) (Set.Icc (X ^ l) (X ^ u)) := by
    intro t ht
    exact ((Real.continuousAt_log (htpos t ht).ne').div_const _).continuousWithinAt
  apply ContinuousOn.div ((continuousOn_betaKernel hl hu).comp hc (fun _ ht => logRatio_mem_Icc hX ht))
    (continuousOn_id.mul continuousOn_const)
  intro t ht
  exact mul_ne_zero (htpos t ht).ne' (pow_ne_zero _ (Real.log_pos hX).ne')

/-- The substitution beta = log(t)/log(X), proved by differentiating the composed primitive. -/
theorem integral_logKernel {X A k l u : ℝ}
    (hX : 1 < X) (hl : 0 < l) (hlu : l ≤ u) (hu : u < A) :
    (∫ t in (X ^ l)..(X ^ u), logKernel X A k t) =
      (betaPrimitive A k u - betaPrimitive A k l) / Real.log X := by
  have hXpos : 0 < X := by linarith
  have hends : X ^ l ≤ X ^ u := Real.rpow_le_rpow_of_exponent_le hX.le hlu
  have hd : ∀ t ∈ Set.uIcc (X ^ l) (X ^ u),
      HasDerivAt (fun t => betaPrimitive A k (logRatio X t) / Real.log X)
        (logKernel X A k t) t := by
    rw [Set.uIcc_of_le hends]
    intro t ht
    have hb := logRatio_mem_Icc hX ht
    exact hasDerivAt_logPrimitive hX ((Real.rpow_pos_of_pos hXpos l).trans_le ht.1)
      (hl.trans_le hb.1) (hb.2.trans_lt hu)
  have hint : IntervalIntegrable (logKernel X A k) MeasureTheory.volume (X ^ l) (X ^ u) :=
    (continuousOn_logKernel hX hl hu).intervalIntegrable_of_Icc hends
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, logRatio_rpow hX,
    logRatio_rpow hX]
  ring

/-- Exact original-variable integral, including the logarithmic substitution. -/
theorem weighted_log_integral {X A k l u : ℝ}
    (hX : 1 < X) (hk : k ≠ 0) (hl : 0 < l) (hlu : l ≤ u) (hu : u < A) :
    (∫ t in (X ^ l)..(X ^ u), upperSieveWeight X A k t / (t * Real.log t)) =
      (Real.log (u / l) + (A * k - 1) * Real.log ((A - u) / (A - l))) /
        (A * Real.log X) := by
  have hXpos : 0 < X := by linarith
  have hends : X ^ l ≤ X ^ u := Real.rpow_le_rpow_of_exponent_le hX.le hlu
  have heq : (∫ t in (X ^ l)..(X ^ u), upperSieveWeight X A k t / (t * Real.log t)) =
      ∫ t in (X ^ l)..(X ^ u), logKernel X A k t := by
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le hends]
    intro t ht
    have hb := logRatio_mem_Icc hX ht
    exact upperSieveWeight_div_eq_logKernel hX hk
      ((Real.rpow_pos_of_pos hXpos l).trans_le ht.1) (hl.trans_le hb.1) (hb.2.trans_lt hu)
  rw [heq, integral_logKernel hX hl hlu hu,
    Real.log_div (hl.trans_le hlu).ne' hl.ne',
    Real.log_div (sub_pos.mpr hu).ne' (sub_pos.mpr (hlu.trans_lt hu)).ne']
  dsimp [betaPrimitive]
  ring

/-- Proposition 4.4's displayed integral, in the manuscript's exact normalization. -/
theorem proposition44_integral {X k₁ k₂ α : ℝ}
    (hX : 1 < X) (hk₂ : 0 < k₂) (hkk : k₂ < k₁)
    (hα : α < 1/2 - 1/k₂) :
    (∫ t in (X ^ (1/k₁))..(X ^ (1/k₂)),
      upperSieveWeight X (1/2 - α) k₂ t / (t * Real.log t)) =
      1 / ((1 - 2*α) * Real.log X) *
        (2 * Real.log (k₁/k₂) + (k₂ * (1 - 2*α) - 2) *
          Real.log ((1 - 2*α - 2/k₂) / (1 - 2*α - 2/k₁))) := by
  have hk₁ := hk₂.trans hkk
  have hrec := one_div_lt_one_div_of_lt hk₂ hkk
  rw [weighted_log_integral hX hk₂.ne' (one_div_pos.mpr hk₁) hrec.le (by linarith)]
  have hr : (1/k₂) / (1/k₁) = k₁/k₂ := by field_simp
  have hn : 1 - 2*α - 2/k₂ = 2 * (1/2 - α - 1/k₂) := by ring
  have hd : 1 - 2*α - 2/k₁ = 2 * (1/2 - α - 1/k₁) := by ring
  rw [hr, hn, hd, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  have hA : (1/2 : ℝ) - α ≠ 0 := (lt_trans (one_div_pos.mpr hk₂) (by linarith)).ne'
  have htwo : 1 - 2*α ≠ 0 := by intro h; apply hA; linarith
  field_simp [hA, htwo, (Real.log_pos hX).ne']
  ring

/-- The endpoint term used in the Greaves bound is indeed the maximum weight. -/
theorem upperSieveWeight_le_endpoint {X A k l t : ℝ}
    (hX : 1 < X) (hk : 0 < k) (hA : 1/k < A)
    (ht : t ∈ Set.Icc (X ^ l) (X ^ (1/k))) :
    upperSieveWeight X A k t ≤ (1 - k*l) / ((A - l) * Real.log X) := by
  rw [← upperSieveWeight_lower_endpoint hX hk.ne']
  exact (strictAntiOn_upperSieveWeight hX hk hA).antitoneOn
    ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1

noncomputable def reciprocalWeight (y t : ℝ) : ℝ := 1 - Real.log t / Real.log y

noncomputable def reciprocalPrimitive (y t : ℝ) : ℝ :=
  Real.log (Real.log t) - Real.log t / Real.log y

theorem hasDerivAt_reciprocalPrimitive {y t : ℝ} (hy : 1 < y) (ht : 1 < t) :
    HasDerivAt (reciprocalPrimitive y) (reciprocalWeight y t / (t * Real.log t)) t := by
  have htpos : 0 < t := by linarith
  have hl := Real.hasDerivAt_log htpos.ne'
  convert (hl.log (Real.log_pos ht).ne').sub (hl.div_const (Real.log y)) using 1
  dsimp [reciprocalPrimitive, reciprocalWeight]
  field_simp [htpos.ne', (Real.log_pos ht).ne', (Real.log_pos hy).ne']
  ring

theorem strictAntiOn_reciprocalWeight {y : ℝ} (hy : 1 < y) :
    StrictAntiOn (reciprocalWeight y) (Set.Ioi 0) := by
  intro t ht u _ htu
  dsimp [reciprocalWeight]
  have := (div_lt_div_iff_of_pos_right (Real.log_pos hy)).mpr (Real.log_lt_log ht htu)
  linarith

theorem reciprocalWeight_nonneg {y t : ℝ} (hy : 1 < y) (ht : 0 < t) (hty : t ≤ y) :
    0 ≤ reciprocalWeight y t := by
  have hh := Real.log_le_log ht hty
  have hdiv : Real.log t / Real.log y ≤ 1 := (div_le_one (Real.log_pos hy)).mpr hh
  dsimp [reciprocalWeight]
  linarith

theorem reciprocalWeight_upper_endpoint {y : ℝ} (hy : 1 < y) :
    reciprocalWeight y y = 0 := by
  simp [reciprocalWeight, (Real.log_pos hy).ne']

theorem integral_reciprocalWeight {z y : ℝ} (hz : 1 < z) (hzy : z ≤ y) :
    (∫ t in z..y, reciprocalWeight y t / (t * Real.log t)) =
      Real.log (Real.log y / Real.log z) - 1 + Real.log z / Real.log y := by
  have hy := hz.trans_le hzy
  have htpos : ∀ t ∈ Set.Icc z y, 0 < t := fun t ht => lt_trans zero_lt_one (hz.trans_le ht.1)
  have hc : ContinuousOn Real.log (Set.Icc z y) := by
    intro t ht
    exact (Real.continuousAt_log (htpos t ht).ne').continuousWithinAt
  have hc' : ContinuousOn (fun t => reciprocalWeight y t / (t * Real.log t))
      (Set.Icc z y) := by
    apply ContinuousOn.div (continuousOn_const.sub (hc.div_const _)) (continuousOn_id.mul hc)
    intro t ht
    exact mul_ne_zero (htpos t ht).ne' (Real.log_pos (hz.trans_le ht.1)).ne'
  have hd : ∀ t ∈ Set.uIcc z y, HasDerivAt (reciprocalPrimitive y)
      (reciprocalWeight y t / (t * Real.log t)) t := by
    rw [Set.uIcc_of_le hzy]
    intro t ht
    exact hasDerivAt_reciprocalPrimitive hy (hz.trans_le ht.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc'.intervalIntegrable_of_Icc hzy)]
  rw [Real.log_div (Real.log_pos hy).ne' (Real.log_pos hz).ne']
  dsimp [reciprocalPrimitive]
  rw [div_self (Real.log_pos hy).ne']
  ring

/-- The integral part of the reciprocal prime-sum majorant Wrec. -/
theorem weighted_reciprocal_integral {X k₁ k₂ : ℝ}
    (hX : 1 < X) (hk₂ : 0 < k₂) (hkk : k₂ < k₁) :
    (∫ t in (X ^ (1/k₁))..(X ^ (1/k₂)),
      reciprocalWeight (X ^ (1/k₂)) t / (t * Real.log t)) =
      Real.log (k₁/k₂) - 1 + k₂/k₁ := by
  have hk₁ := hk₂.trans hkk
  have hrec := one_div_lt_one_div_of_lt hk₂ hkk
  rw [integral_reciprocalWeight (Real.one_lt_rpow hX (one_div_pos.mpr hk₁))
    (Real.rpow_le_rpow_of_exponent_le hX.le hrec.le)]
  rw [Real.log_rpow (by linarith : 0 < X), Real.log_rpow (by linarith : 0 < X)]
  have hlog := (Real.log_pos hX).ne'
  have hratio : ((1/k₂) * Real.log X) / ((1/k₁) * Real.log X) = k₁/k₂ := by
    field_simp
    ring
  have hratio' : ((1/k₁) * Real.log X) / ((1/k₂) * Real.log X) = k₂/k₁ := by
    field_simp
    ring
  rw [hratio, hratio']

noncomputable def weightedReciprocalBound (X k₁ k₂ : ℝ) : ℝ :=
  Real.log (k₁/k₂) - 1 + k₂/k₁ +
    5 * k₁^3 / (Real.log X)^3 * (1 - k₂/k₁)

/-- Exact evaluation of the integral plus endpoint error used for Wrec(X). -/
theorem weightedReciprocalBound_eq_integral_error {X k₁ k₂ : ℝ}
    (hX : 1 < X) (hk₂ : 0 < k₂) (hkk : k₂ < k₁) :
    (∫ t in (X ^ (1/k₁))..(X ^ (1/k₂)),
      reciprocalWeight (X ^ (1/k₂)) t / (t * Real.log t)) +
      5 / (Real.log (X ^ (1/k₁)))^3 *
        reciprocalWeight (X ^ (1/k₂)) (X ^ (1/k₁)) =
      weightedReciprocalBound X k₁ k₂ := by
  rw [weighted_reciprocal_integral hX hk₂ hkk]
  dsimp [reciprocalWeight, weightedReciprocalBound]
  rw [Real.log_rpow (by linarith : 0 < X), Real.log_rpow (by linarith : 0 < X)]
  have hk₁ := (hk₂.trans hkk).ne'
  have hlog := (Real.log_pos hX).ne'
  field_simp
  ring

end Oppermann

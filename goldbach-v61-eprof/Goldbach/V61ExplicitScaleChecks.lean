import Goldbach.V61ExplicitDensity

noncomputable section
namespace Goldbach.ExplicitP2P3
open TwinBrunSieve

private theorem log_upper_tangent {x a : ℝ} (hx : 0<x) (ha : 0<a) :
    Real.log x-Real.log a ≤ (x-a)/a := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx ha)
  rw [Real.log_div hx.ne' ha.ne'] at h
  rw [sub_div, div_self ha.ne']
  exact h

private def levelLoss (L : ℝ) : ℝ :=
  Real.log 25000000+Real.log (Real.log L)

private theorem loss_ratio_decreases {L K : ℝ} (hL : 5290≤L) (hLK : L<K) :
    levelLoss K/K < levelLoss L/L := by
  have hL0 : 0<L := by linarith only [hL]
  have hK0 := hL0.trans hLK
  have hlogL : 1≤Real.log L := by
    apply (Real.le_log_iff_exp_le hL0).mpr
    linarith only [hL,Real.exp_one_lt_d9]
  have hlogL0 : 0<Real.log L := zero_lt_one.trans_le hlogL
  have hlogK := hlogL0.trans_le (Real.log_le_log hL0 hLK.le)
  have hloss : 1 < levelLoss L := by
    have hbig : 1<Real.log (25000000 : ℝ) :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith only [Real.exp_one_lt_d9])
    have hloglog : 0≤Real.log (Real.log L) := Real.log_nonneg hlogL
    dsimp [levelLoss]
    linarith only [hbig,hloglog]
  have hupper : levelLoss K-levelLoss L ≤ (K-L)/L := by
    have h₁ := log_upper_tangent hK0 hL0
    have h₂ := log_upper_tangent hlogK hlogL0
    have hnonneg := sub_nonneg.mpr (Real.log_le_log hL0 hLK.le)
    have h₃ : (Real.log K-Real.log L)/(Real.log L) ≤ Real.log K-Real.log L :=
      (div_le_self hnonneg hlogL)
    have h₄ := (h₂.trans h₃).trans h₁
    unfold levelLoss
    linarith only [h₄]
  have h₁ := (le_div_iff₀ hL0).mp hupper
  have h₂ := mul_lt_mul_of_pos_right hloss (sub_pos.mpr hLK)
  apply (div_lt_div_iff₀ hK0 hL0).mpr
  nlinarith only [h₁,h₂]

private theorem theta_eq_loss {M : ℝ} (hM : 10^2300≤M) :
    theta M = 1-levelLoss (Real.log M)/Real.log M := by
  have hM0 : 0<M := (by positivity : (0 : ℝ)<10^2300).trans_le hM
  have hL := log_ge_at_threshold hM
  have hL0 : 0<Real.log M := by linarith only [hL]
  have hL1 : 1<Real.log M := by linarith only [hL]
  have hlog := Real.log_pos hL1
  unfold theta level levelLoss
  rw [Real.log_div hM0.ne' (mul_pos (by norm_num) hlog).ne',
    Real.log_mul (by norm_num) hlog.ne', sub_div, div_self hL0.ne']

/-- The exact level exponent is strictly increasing on the full stated range. -/
theorem theta_strictMonoOn_at_threshold : StrictMonoOn theta (Set.Ici ((10 : ℝ)^2300)) := by
  intro M hM T hT hMT
  have hM' : (10 : ℝ)^2300 ≤ M := hM
  have hT' : (10 : ℝ)^2300 ≤ T := hT
  have hM0 : 0<M := (by positivity : (0 : ℝ)<10^2300).trans_le hM'
  rw [theta_eq_loss hM',theta_eq_loss hT']
  exact sub_lt_sub_left (loss_ratio_decreases (log_ge_at_threshold hM')
    ((Real.log_lt_log_iff hM0 (hM0.trans hMT)).mpr hMT)) _

private theorem log_ten_le_231_div_100 : Real.log 10 ≤ (231/100 : ℝ) := by
  have h := rational_log_certificate (x := 10) (q := 5/4)
    (lo := 23/10) (hi := 231/100) 3 10 (by norm_num) (by norm_num [abs_div]) (by norm_num)
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,
      rationalLogError,Finset.sum_range_succ,abs_div])
    (by norm_num [scaledLogApprox,scaledLogError,rationalLogTwo,rationalLogApprox,
      rationalLogError,Finset.sum_range_succ,abs_div])
  convert h.2 using 2
  norm_num

theorem log_buchstabFloor {M : ℝ} (hM : 0<M) :
    Real.log (buchstabFloor M) = Real.log M / 27.2 := by
  unfold buchstabFloor
  rw [Real.log_rpow (Real.rpow_pos_of_pos hM _) _, Real.log_rpow hM _]
  ring

/-- The available comparison modules at log cutoff 6000 begin at these
thresholds for the two exact sieve cutoffs. -/
theorem comparison_domain_at_buchstab_floor {M : ℝ} (hM : 0<M) :
    Real.exp 6000 ≤ buchstabFloor M ↔ Real.exp 163200 ≤ M := by
  have hB : 0<buchstabFloor M :=
    Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hM _) _
  rw [← Real.log_le_log_iff (Real.exp_pos _) hB,
    ← Real.log_le_log_iff (Real.exp_pos _) hM, Real.log_exp, Real.log_exp, log_buchstabFloor hM]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ)<27.2)]
  norm_num

theorem comparison_domain_at_root_cutoff {M : ℝ} (hM : 0<M) :
    Real.exp 6000 ≤ sieveCutoff M ↔ Real.exp 40800 ≤ M := by
  have hz : 0<sieveCutoff M := Real.rpow_pos_of_pos hM _
  have hlog : Real.log (sieveCutoff M) = (5/34 : ℝ)*Real.log M := Real.log_rpow hM _
  rw [← Real.log_le_log_iff (Real.exp_pos _) hz,
    ← Real.log_le_log_iff (Real.exp_pos _) hM, Real.log_exp, Real.log_exp, hlog]
  constructor <;> intro h <;> linarith only [h]

theorem comparison_cutoffs_fail_at_threshold :
    sieveCutoff ((10 : ℝ)^2300) < Real.exp 6000 ∧
    buchstabFloor ((10 : ℝ)^2300) < Real.exp 6000 := by
  have hM0 : (0 : ℝ)<10^2300 := by positivity
  have hlog : Real.log ((10 : ℝ)^2300) ≤ 5313 := by
    rw [Real.log_pow]
    norm_num
    linarith only [log_ten_le_231_div_100]
  have hroot : ((10 : ℝ)^2300) < Real.exp 40800 :=
    (Real.log_lt_iff_lt_exp hM0).mp (by linarith only [hlog])
  have hfloor : ((10 : ℝ)^2300) < Real.exp 163200 :=
    (Real.log_lt_iff_lt_exp hM0).mp (by linarith only [hlog])
  exact ⟨lt_of_not_ge (fun h => (not_le_of_gt hroot) ((comparison_domain_at_root_cutoff hM0).mp h)),
    lt_of_not_ge (fun h => (not_le_of_gt hfloor) ((comparison_domain_at_buchstab_floor hM0).mp h))⟩

/-- The explicit expression cited for the finite-prime profile error. -/
def displayedProfileBudget (z : ℝ) : ℝ :=
  1/(Real.log z)^2 + 1/z + z/(z-1)*(64/(325*(z-1)) + 1920/(1001*(z-1)^2))

theorem displayed_profile_budget_at_most_two_millionths {M : ℝ} (hM : 10^2300 ≤ M) :
    displayedProfileBudget (sieveCutoff M) ≤ 2/1000000 := by
  let z := sieveCutoff M
  have hz0 : 0 < z := by linarith only [cutoff_ge_at_threshold hM]
  have hlog : 777 ≤ Real.log z := by
    change 777≤Real.log (sieveCutoff M)
    rw [log_cutoff_at_threshold hM]
    linarith only [log_ge_at_threshold hM]
  have he := Real.sum_le_exp_of_nonneg (x := (777 : ℝ)) (by norm_num) 5
  have hz : (100000000 : ℝ) ≤ z := by
    have h : (100000000 : ℝ) ≤ ∑ i ∈ Finset.range 5, (777 : ℝ)^i / i.factorial := by
      norm_num [Finset.sum_range_succ,Nat.factorial]
    exact h.trans (he.trans ((Real.exp_le_exp.mpr hlog).trans_eq (Real.exp_log hz0)))
  have hz' : (99999999 : ℝ) ≤ z-1 := by linarith only [hz]
  have hlogSq : (777 : ℝ)^2 ≤ (Real.log z)^2 := pow_le_pow_left₀ (by norm_num) hlog 2
  have h₁ := one_div_le_one_div_of_le (by norm_num : (0 : ℝ)<777^2) hlogSq
  have h₂ := one_div_le_one_div_of_le (by norm_num : (0 : ℝ)<100000000) hz
  have h₃ := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ)≤64)
    (by norm_num : (0 : ℝ)<325*99999999)
    (mul_le_mul_of_nonneg_left hz' (by norm_num : (0 : ℝ)≤325))
  have h₄ := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ)≤1920)
    (by norm_num : (0 : ℝ)<1001*99999999^2)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hz' 2) (by norm_num : (0 : ℝ)≤1001))
  have hratio : z/(z-1) ≤ 2 := by
    apply (div_le_iff₀ (by linarith only [hz])).mpr
    linarith only [hz]
  have hmain := mul_le_mul hratio (add_le_add h₃ h₄)
    (show 0≤64/(325*(z-1))+1920/(1001*(z-1)^2) by positivity) (by norm_num : (0 : ℝ)≤2)
  change 1/(Real.log z)^2 + 1/z + z/(z-1)*(64/(325*(z-1))+1920/(1001*(z-1)^2)) ≤ _
  exact (add_le_add (add_le_add h₁ h₂) hmain).trans (by norm_num)

/-- At the threshold the displayed error expression itself exceeds the
smaller number, so that number needs an additional analytic estimate. -/
theorem displayed_profile_budget_exceeds_printed_number :
    (3.8/10^8 : ℝ) < displayedProfileBudget (sieveCutoff ((10 : ℝ)^2300)) := by
  let M : ℝ := (10 : ℝ)^2300
  let z := sieveCutoff M
  have hzbig : 200000≤z := cutoff_ge_at_threshold (le_rfl : (10 : ℝ)^2300≤M)
  have hupper : Real.log z ≤ 800 := by
    dsimp only [z]
    rw [log_cutoff_at_threshold (le_rfl : (10 : ℝ)^2300≤M)]
    rw [Real.log_pow]
    norm_num
    linarith only [log_ten_le_231_div_100]
  have hlog0 : 0<Real.log z := Real.log_pos (by linarith only [hzbig])
  have h₁ := one_div_le_one_div_of_le (sq_pos_of_pos hlog0)
    (pow_le_pow_left₀ hlog0.le hupper 2)
  have hnon : 0 ≤ (1 : ℝ)/z+z/(z-1)*(64/(325*(z-1))+1920/(1001*(z-1)^2)) := by
    have hz : 0<z := by linarith only [hzbig]
    have hz' : 0<z-1 := by linarith only [hzbig]
    positivity
  change (3.8/10^8 : ℝ) < displayedProfileBudget z
  unfold displayedProfileBudget
  linarith only [h₁,hnon]

end Goldbach.ExplicitP2P3

import Pass90CenterPeak

namespace TwinBrunSieve.Certificate90Fourier
open MeasureTheory Set
open scoped ComplexConjugate BigOperators
local notation "𝕋" => AddCircle (1 : ℝ)

noncomputable def realEnergy (s : Finset ℤ) (u : ℝ) : ℝ :=
  ‖sieveFourierPolynomial s (fun _ => 1) (u:𝕋)‖^2

theorem realEnergy_continuous (s : Finset ℤ) : Continuous (realEnergy s) :=
  ((sieveFourierPolynomial s _).continuous.comp (AddCircle.continuous_mk' _)).norm.pow 2

theorem realEnergy_neg (s : Finset ℤ) (u : ℝ) : realEnergy s (-u) = realEnergy s u := by
  have he (n : ℤ) : fourier n ((-u:ℝ):𝕋) = starRingEnd ℂ (fourier n (u:𝕋)) := by
    have hneg : ((-u:ℝ):𝕋) = -(u:𝕋) := by simp
    rw [hneg,fourier_apply,smul_neg]
    exact fourier_neg'
  simp only [realEnergy,sieveFourierPolynomial_apply,one_mul,he,← map_sum,RCLike.norm_conj]

theorem originEnergy_real {r : ℝ} (h : r≤1/2) (s : Finset ℤ) :
    originEnergy s r = ∫ t in Ioo (-r) r, realEnergy s t := by
  classical
  let F := fun x : 𝕋 => ‖sieveFourierPolynomial s (fun _ => 1) x‖^2
  unfold originEnergy
  rw [← integral_indicator measurableSet_ball,← integral_indicator measurableSet_Ioo]
  apply unitTorus_integral_eq_real
  · intro t ht
    have hn : ‖(t:𝕋)‖=|t| := (AddCircle.norm_coe_eq_abs_iff 1 (by norm_num)).mpr (by
      rw [abs_one,abs_le]; exact ⟨by linarith [ht.1],ht.2.le⟩)
    have hm : (t:𝕋)∈Metric.ball 0 r ↔ t∈Ioo (-r) r := by
      simp only [Metric.mem_ball,dist_zero_right,hn,abs_lt,mem_Ioo]
    by_cases hh : t∈Ioo (-r) r
    · rw [indicator_of_mem hh,indicator_of_mem (hm.mpr hh)]; rfl
    · rw [indicator_of_not_mem hh,indicator_of_not_mem (mt hm.mp hh)]
  · intro t ht
    apply indicator_of_not_mem
    exact fun hm => (not_lt.mpr (h.trans ht)) (abs_lt.mpr hm)

theorem half_arc_energy {r : ℝ} (hr : 0≤r) (hr' : r≤1/2) (s : Finset ℤ) :
    originEnergy s r = 2 * ∫ t in (0:ℝ)..r, realEnergy s t := by
  rw [originEnergy_real hr' s,← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le (by linarith : -r≤r)]
  have h := intervalIntegral.integral_comp_neg (a:=0) (b:=r) (realEnergy s)
  simp only [neg_zero,realEnergy_neg] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((realEnergy_continuous s).intervalIntegrable (-r) 0) ((realEnergy_continuous s).intervalIntegrable 0 r),← h]
  ring

theorem truncated_half_arc {a r : ℝ} (ha : 0≤a) (har : a≤r) (hr : r≤1/2) (s : Finset ℤ) :
    2*(∫ t in (0:ℝ)..a, realEnergy s t) ≤ originEnergy s r := by
  rw [half_arc_energy (ha.trans har) hr]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((realEnergy_continuous s).intervalIntegrable 0 a) ((realEnergy_continuous s).intervalIntegrable a r)]
  exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg har (fun x _ => sq_nonneg _))
end TwinBrunSieve.Certificate90Fourier

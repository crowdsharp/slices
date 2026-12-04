import Cosine108

namespace TwinBrunSieve.Certificate108
open Certificate90Fourier MeasureTheory Set
open scoped BigOperators
set_option maxHeartbeats 2000000
noncomputable def sineLower (m : ℕ) (b : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (2*m), ((-1:ℝ)^k/(2*k).factorial)*(b^(2*k+1)/(2*k+1:ℕ))

theorem sine_lower_variable_order {b : ℝ} {m : ℕ} (hb : 0≤b) (hu : b≤4*(m:ℝ)+1) :
    sineLower m b ≤ Real.sin b := by
  have h (k : ℕ) : Continuous (fun w : ℝ => cosineTerm w k) := by unfold cosineTerm; fun_prop
  have he : (∫ w in Icc (0:ℝ) b, cosineLower m w) = sineLower m b := by
    unfold cosineLower sineLower
    rw [integral_finset_sum _ (fun k _ => (h k).continuousOn.integrableOn_compact isCompact_Icc)]
    apply Finset.sum_congr rfl
    intro k _
    simp only [cosineTerm,div_eq_mul_inv,integral_mul_const,integral_const_mul]
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hb,integral_pow]
    simp
    ring
  have hi : (∫ w in Icc (0:ℝ) b, cosineLower m w) ≤ ∫ w in Icc (0:ℝ) b, Real.cos w := setIntegral_mono_on
    ((continuous_finset_sum _ (fun k _ => h k)).continuousOn.integrableOn_compact isCompact_Icc)
    (Real.continuous_cos.continuousOn.integrableOn_compact isCompact_Icc)
    measurableSet_Icc (fun w hw => cosine_lower_variable_order hw.1 (hw.2.trans hu))
  change (∫ w in Icc (0:ℝ) b, cosineLower m w) ≤ ∫ w in Icc (0:ℝ) b, Real.cos w at hi
  rw [he,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hb,integral_cos] at hi
  simpa using hi

def sineRat (m : ℕ) (b : ℚ) : ℚ :=
  ∑ k ∈ Finset.range (2*m), ((-1:ℚ)^k/(2*k).factorial)*(b^(2*k+1)/(2*k+1:ℕ))
theorem sineRat_exact (m : ℕ) (b : ℚ) : (sineRat m b:ℝ)=sineLower m b := by
  unfold sineRat sineLower
  push_cast
  rfl

noncomputable def signedLoss (b : ℝ) : ℝ :=
  min (min (b^2) ((8/3)*b+5/3))
    (max 0 ((8/3)*b-(14/9)*sineLower 16 b-(1/9)*sineLower 16 (2*b)))
def lossRat (b : ℚ) : ℚ :=
  min (min (b^2) ((8/3)*b+5/3))
    (max 0 ((8/3)*b-(14/9)*sineRat 16 b-(1/9)*sineRat 16 (2*b)))
theorem lossRat_exact (b : ℚ) : (lossRat b:ℝ)=signedLoss b := by
  unfold lossRat signedLoss
  push_cast
  simp only [sineRat_exact,Rat.cast_mul,Rat.cast_ofNat]

theorem signedLoss_nonneg {b : ℝ} (hb : 0≤b) : 0≤signedLoss b := by
  unfold signedLoss
  exact le_min (le_min (sq_nonneg b) (by positivity)) (le_max_left _ _)
end TwinBrunSieve.Certificate108

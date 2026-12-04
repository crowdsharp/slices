import Goldbach.Rung10SourceEndpoints

/-! Exact C3/C5 interval evaluations from the source's eleventh DP stage.
These are the source's rounded logarithmic caps, independent of score margins. -/
set_option Elab.async false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
namespace Goldbach
namespace SourcePower
namespace Rung10
open FixedPoint Logarithm RankinSeries

def logU : Interval := lnInterval (point uFixed)
def halfBase : Interval := divCode (10^15) upperBase (exact (10^15) 2)
def logHalf : Interval := lnInterval halfBase

def C3 : Interval := sub (exact (10^15) 4) (divCode (10^15) (lnInterval upperBase) logU)
def C5 : Interval := sub (exact (10^15) 6)
  (divCode (10^15) (mulCode (10^15) (exact (10^15) 2) logHalf) logU)
def jointCap : Interval := minimum C3 C5

theorem logU_output : logU = ⟨12975066999021448,12975066999021449⟩ := by
  rw [logU,fixed_endpoints.2.2,lnInterval_point_eq_lnRat]
  change lnRat 431519076827765469016 1000000000000000 = _
  have hn : (431519076827765469016 : ℕ).size = 69 :=
    size_eq_of_power_bounds (by norm_num) (by norm_num) (by norm_num)
  have hd : (1000000000000000 : ℕ).size = 50 :=
    size_eq_of_power_bounds (by norm_num) (by norm_num) (by norm_num)
  rw [← rationalLogKernel_eq hn hd]
  simp only [rationalLogKernel,logTwo_eq]
  decide +kernel

theorem halfBase_output : halfBase = point 158113883008419000000000000 := by decide +kernel

theorem logHalf_output : logHalf = ⟨25786581388871580,25786581388871581⟩ := by
  rw [logHalf,halfBase_output,lnInterval_point_eq_lnRat]
  change lnRat 158113883008419000000000000 1000000000000000 = _
  have hn : (158113883008419000000000000 : ℕ).size = 88 :=
    size_eq_of_power_bounds (by norm_num) (by norm_num) (by norm_num)
  have hd : (1000000000000000 : ℕ).size = 50 :=
    size_eq_of_power_bounds (by norm_num) (by norm_num) (by norm_num)
  rw [← rationalLogKernel_eq hn hd]
  simp only [rationalLogKernel,logTwo_eq]
  decide +kernel

theorem C3_output : C3 = ⟨1959183673469387,1959183673469389⟩ := by
  rw [C3,upperBase_log,logU_output]
  decide +kernel

theorem C5_output : C5 = ⟨2025210291273817,2025210291273819⟩ := by
  rw [C5,logHalf_output,logU_output]
  decide +kernel

theorem jointCap_output : jointCap = ⟨1959183673469387,1959183673469389⟩ := by
  rw [jointCap,C3_output,C5_output]
  decide +kernel

theorem jointCap_ge_thirty_nine_twentieths : (39/20 : ℝ) ≤ (jointCap.lo : ℝ)/(10^15 : ℝ) := by
  rw [jointCap_output]
  norm_num

theorem logU_sound : Contains (10^15) logU sourceA := by
  have h := lnInterval_sound
    (by rw [fixed_endpoints.2.2]; norm_num [point] : 0 < (point uFixed).lo)
    (point_sound (by norm_num : (0 : ℤ) < 10^15) uFixed)
  simpa only [logU,sourceA,Int.cast_pow,Int.cast_ofNat] using h

theorem logHalf_sound : Contains (10^15) logHalf (Real.log (sourceTop/2)) := by
  have hpt : Contains (10^15) upperBase sourceTop := by
    convert point_sound (by norm_num : (0 : ℤ) < 10^15) 316227766016838000000000000 using 1
    norm_num [sourceTop,upperBase]
  have hb : Contains (10^15) halfBase (sourceTop/2) :=
    divCode_sound (by norm_num : (0 : ℤ) < 10^15)
      (Or.inl (by norm_num [exact]))
      hpt
      (exact_sound (10^15) 2)
  exact lnInterval_sound (by rw [halfBase_output]; norm_num [point]) hb

theorem jointCap_sound : Contains (10^15) jointCap
    (min (4-Real.log sourceTop/sourceA) (6-2*Real.log (sourceTop/2)/sourceA)) := by
  have hz : ZeroFree logU := Or.inl (by rw [logU_output]; norm_num)
  have hb : Contains (10^15) (lnInterval upperBase) (Real.log sourceTop) := by
    have h := lnInterval_sound (by norm_num [upperBase,point] : 0 < upperBase.lo)
      (point_sound (by norm_num : (0 : ℤ) < 10^15) 316227766016838000000000000)
    convert h using 1
    norm_num [sourceTop]
  exact minimum_sound (by norm_num : (0 : ℤ) < 10^15)
    (sub_sound (exact_sound (10^15) 4) (divCode_sound (by norm_num) hz hb logU_sound))
    (sub_sound (exact_sound (10^15) 6) (divCode_sound (by norm_num) hz
      (mulCode_sound (by norm_num) (exact_sound (10^15) 2) logHalf_sound) logU_sound))

end Rung10
end SourcePower
end Goldbach

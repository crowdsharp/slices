import Amplitude98
import BinSum99
import BinsData99

namespace TwinBrunSieve.Certificate99
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
open Certificate76 Certificate90Fourier MeasureTheory Set
open scoped BigOperators
noncomputable def finiteGain (j : ℕ) : ℝ := j*(code99 j:ℝ)/10^9
theorem finite_gain_round_down {j : ℕ} (hj : 0<j) :
    finiteGain j ≤ max 0 (peakPrimitive (cap99 j)/(31416/10000) - (min ((cap99 j)^2) (3*cap99 j+1)*(104/100000)+2*cap99 j*(1/10000))/(314159/100000) -
      linearWeight regularTheta ((j-1:ℕ)/512)) := by
  have hn : (0:ℚ)<j := by exact_mod_cast hj
  have h := Nat.floor_le (show 0 ≤ (10^9:ℚ)*max 0 (primitiveRat (cap99 j)/(31416/10000) - (min ((cap99 j)^2) (3*cap99 j+1)*(104/100000)+2*cap99 j*(1/10000))/(314159/100000) -
      baselineRat ((j-1:ℕ)/512)) / j from div_nonneg (mul_nonneg (by norm_num) (le_max_left _ _)) hn.le)
  change (code99 j:ℚ) ≤ _ at h
  have hq : (j:ℚ)*code99 j/10^9 ≤ max 0 (primitiveRat (cap99 j)/(31416/10000) - (min ((cap99 j)^2) (3*cap99 j+1)*(104/100000)+2*cap99 j*(1/10000))/(314159/100000) -
      baselineRat ((j-1:ℕ)/512)) := by
    rw [le_div_iff₀ hn] at h
    linarith only [h]
  have hr := Rat.cast_le (K:=ℝ) |>.mpr hq
  push_cast at hr
  push_cast
  simpa only [finiteGain,primitiveRat_exact,baselineRat_exact,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using hr

noncomputable def finiteExtraMass (Q : ℝ) : ℝ :=
  ∑ i ∈ Finset.range 511, finiteGain (i+2)*
    ((fiveRoughJ (binUpper i*Q):ℝ)-(fiveRoughJ (binLower i*Q):ℝ))
noncomputable def finiteWeight (Q : ℝ) (q : ℕ) : ℝ :=
  linearWeight regularTheta (q/Q)+∑ i ∈ Finset.range 511, finiteGain (i+2)*binWeight Q i q

theorem finite_weight_sum {Q : ℝ} (hQ : 0≤Q) :
    (∑ j : fiveRoughModuli Q, (fiveRoughSieve j.val:ℝ)*finiteWeight Q j.val) =
      weightedFiveRoughJ regularTheta Q + finiteExtraMass Q := by
  classical
  rw [Finset.sum_coe_sort (fiveRoughModuli Q) (fun q => (fiveRoughSieve q:ℝ)*finiteWeight Q q)]
  calc
    _ = ∑ q ∈ Finset.Icc 1 ⌊Q⌋₊, (fiveRoughSieve q:ℝ)*finiteWeight Q q :=
      Finset.sum_subset (fun q h => (Finset.mem_filter.mp h).1) (fun q h hn => by simp only [fiveRoughSieve_zero_off_moduli h hn,Rat.cast_zero,zero_mul])
    _ = _ := by
      simp only [finiteWeight,mul_add,Finset.mul_sum,Finset.sum_add_distrib,weightedFiveRoughJ,finiteExtraMass]
      congr 1
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [← bin_weight_sum hQ (Finset.mem_range.mp hi),Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring

open MeasureTheory Set
open scoped BigOperators

end TwinBrunSieve.Certificate99

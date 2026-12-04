import TwinJacobsthal.Pass163HalfInterval
import TwinJacobsthal.Pass100VGlobal

namespace TwinJacobsthal.Pass163
open Pass126 Pass127 Pass128 Pass139 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000

/-- Express the divisor remainder in the manuscript's log-squared scale. -/
theorem half_valid_normalized_remainder {z : ℝ} {t : ℕ} {R : Row} {w : Weight}
    (hz : 1 < z) (hlog : 600001 ≤ Real.log z) (hcost : R.cost ≤ D)
    (h : HalfValid true R t z w) :
    fullNorm z w ≤ (252/10^8:ℝ)*z^((2*t:ℕ)/1024:ℝ)/(Real.log z)^2 := by
  have hlarge := exp_cut_of_scaled_log hz (i:=1) (j:=1) (by decide) (by push_cast; linarith)
  have hzlarge : Real.exp 600000+1 ≤ z := by simpa [meshCut] using hlarge
  have h287 : Real.exp 287+1 ≤ z :=
    (add_le_add_right (Real.exp_le_exp.mpr (by norm_num : (287:ℝ) ≤ 600000)) 1).trans hzlarge
  have hl : 0 < Real.log z := Real.log_pos hz
  have hV := (le_div_iff₀ (sq_pos_of_pos hl)).mpr (Pass100.upper_both_after_exp287 h287).1
  have hD : (R.cost:ℝ) ≤ 10^12 := by exact_mod_cast hcost
  have hP : 0 ≤ z^((2*t:ℕ)/1024:ℝ) := Real.rpow_nonneg (by linarith) _
  have hPmult : 0 ≤ z^((2*t:ℕ)/1024:ℝ)/10^6 := div_nonneg hP (by norm_num)
  refine h.norm.trans ?_
  calc
    _ ≤ halfScale t z*sieveV z*10^12 :=
      mul_le_mul_of_nonneg_left hD (mul_nonneg (half_scale_pos hz t).le (sieveV_pos z).le)
    _ = (z^((2*t:ℕ)/1024:ℝ)/10^6)*sieveV z := by unfold halfScale; ring
    _ ≤ (z^((2*t:ℕ)/1024:ℝ)/10^6)*(2518824/1000000/(Real.log z)^2) :=
      mul_le_mul_of_nonneg_left hV hPmult
    _ ≤ _ := by
      have hCoeff := mul_le_mul_of_nonneg_right
        (by norm_num : (2518824/10^12:ℝ) ≤ 252/10^8) (div_nonneg hP (sq_nonneg (Real.log z)))
      convert hCoeff using 1 <;> ring

theorem count_of_half_valid_normalized {z : ℝ} {t : ℕ} {R : Row} {w : Weight}
    (hz : 1 < z) (hlog : 600001 ≤ Real.log z) (hcost : R.cost ≤ D)
    (h : HalfValid true R t z w) (B : ℕ → Finset ℕ)
    (hB : ∀ p ∈ strictSievePrimes z, ∀ r ∈ B p, r < p)
    (hcard : ∀ p ∈ strictSievePrimes z, (B p).card ≤ 2) (L : ℕ) :
    (L:ℝ)*sieveV z*(((D:ℝ)-R.cost)/D) -
      (252/10^8:ℝ)*z^((2*t:ℕ)/1024:ℝ)/(Real.log z)^2 ≤ strictIntervalCount z B L := by
  have hM : (D:ℝ)-R.cost ≤ scaledMain D z w := by
    have hs : (D:ℝ)-scaledMain D z w ≤ R.cost := h.main
    linarith only [hs]
  have hm := mul_le_mul_of_nonneg_left (scaledMain_lower (by norm_num [D]) w hM) (Nat.cast_nonneg L)
  have hn := half_valid_normalized_remainder hz hlog hcost h
  have hcount := full_norm_interval_lower h.sign B hB hcard L
  linarith only [hm,hn,hcount]

end
end TwinJacobsthal.Pass163

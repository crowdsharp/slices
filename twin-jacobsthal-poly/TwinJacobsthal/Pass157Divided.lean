import TwinJacobsthal.Pass157FractionalSweep
import TwinJacobsthal.Pass156Divided

namespace TwinJacobsthal.Pass157
open Pass126 Pass127 Pass128 Pass138 Pass139 Pass146 Pass152 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 6000000

theorem quarter_divided {z : ℝ} (hz : 1 < z) (hlog : 7641000 ≤ Real.log z)
    {i k p : ℕ} (hi : 4374 ≤ i) (hk : quarterGrid (k-1024))
    (hp : p ∈ primeBin (meshCut z i (k+1)) (meshCut z i k)) :
    let w := fractionalUpper p (k-1024)
    scaledMain D p w ≤ upper (k-1024) ∧
      SieveUpper (strictSievePrimes (p:ℝ)) w ∧
      fullNorm p w ≤ dividedLevel z i p*sieveV p/10^69 := by
  have hp₁ : (1:ℝ) < p := by exact_mod_cast (mem_primeBin.mp hp).1.one_lt
  have h := quarter_grid_row hk
  have hj := hk
  unfold quarterGrid at hj
  have he : k-1024+1025=k+1 := by omega
  have hh := h.2
  rw [he] at hh
  have hr : ((k+1:ℕ):ℝ)*(quarterHeight (k-1024):ℝ) ≤ 4374*7641000 := by exact_mod_cast hh
  have hbase : (4374:ℝ)*7641000 ≤ (i:ℝ)*Real.log z :=
    mul_le_mul (by exact_mod_cast hi) hlog (by norm_num) (Nat.cast_nonneg _)
  have hl := log_scale_above_mesh hz (show 0 < i by omega) (show 0 < k+1 by omega)
    (mem_primeBin.mp hp).2.1
  have hchild := le_of_mul_le_mul_left (hr.trans (hbase.trans hl.2)) (by positivity)
  have hs := quarter_upper_certificate hp₁ hk hchild
  have hm : (D:ℝ)+quarterExcess (k-1024) ≤ upper (k-1024) := by exact_mod_cast h.1
  refine ⟨hs.1.trans hm,hs.2.1,hs.2.2.trans ?_⟩
  have hdiv := divided_level_above_grid hz (show 0 < i by omega) (show 1024 ≤ k by omega) hp
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv (sieveV_pos _).le) (by norm_num)

theorem previous_divided_tight {z : ℝ} (hz : 1 < z) (hlog : 7593000 ≤ Real.log z)
    {i k p : ℕ} (hi : 4374 ≤ i) (hk : Pass156.refinedGrid (k-1024))
    (hp : p ∈ primeBin (meshCut z i (k+1)) (meshCut z i k)) :
    let w := fractionalUpper p (k-1024)
    scaledMain D p w ≤ upper (k-1024) ∧
      SieveUpper (strictSievePrimes (p:ℝ)) w ∧
      fullNorm p w ≤ dividedLevel z i p*sieveV p/10^69 := by
  have hp₁ : (1:ℝ) < p := by exact_mod_cast (mem_primeBin.mp hp).1.one_lt
  have hmain := Pass156.refined_divided hz hlog hi hk hp
  have h := (Pass156.refined_grid_row hk).2
  have hj := hk
  unfold Pass156.refinedGrid at hj
  rw [show k-1024+1025=k+1 by omega] at h
  have hr : ((k+1:ℕ):ℝ)*(Pass156.refinedHeight (k-1024):ℝ) ≤ 4374*7593000 := by exact_mod_cast h
  have hbase : (4374:ℝ)*7593000 ≤ (i:ℝ)*Real.log z :=
    mul_le_mul (by exact_mod_cast hi) hlog (by norm_num) (Nat.cast_nonneg _)
  have hl := log_scale_above_mesh hz (show 0 < i by omega) (show 0 < k+1 by omega)
    (mem_primeBin.mp hp).2.1
  have hchild := le_of_mul_le_mul_left (hr.trans (hbase.trans hl.2)) (by positivity)
  have hR := reference_height_le hp₁ (show 32 ≤ k-1024 by omega) hchild
  have hready : CandidateReady plan (rootReference p (k-1024)) 12 ((k-1024)/32) :=
    ((Nat.cast_le (α:=ℝ)).mpr (le_max_right (Pass156.refinedPlan.candidateHeight 12 ((k-1024)/32)) _)).trans hR
  have hnorm := tight_fractional_norm hp₁ (by omega) (by omega) hready
  have hdiv := divided_level_above_grid hz (show 0 < i by omega) (show 1024 ≤ k by omega) hp
  exact ⟨hmain.1,hmain.2.1,hnorm.trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdiv (sieveV_pos _).le) (by norm_num))⟩

end
end TwinJacobsthal.Pass157

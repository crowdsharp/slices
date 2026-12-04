import TwinJacobsthal.Pass142Budget
import TwinJacobsthal.Pass140Divided

namespace TwinJacobsthal.Pass142
open Pass126 Pass127 Pass128 Pass137 Pass138 Pass139 Pass140 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 3000000

def middleFirstBin (i : ℕ) : ℕ :=
  if 4230 ≤ i then 14976 else if 3308 ≤ i then 16096 else if 3200 ≤ i then 17024 else 17696

def middleDepth (i k : ℕ) : ℕ :=
  if k < 16096 then 4 else if 3200 ≤ i then 3 else 2

theorem middle_first_bounds (i : ℕ) : 14976 ≤ middleFirstBin i ∧ middleFirstBin i ≤ firstBin i := by
  unfold middleFirstBin firstBin
  split
  · split <;> decide
  · split
    · split <;> decide
    · split <;> decide

private theorem divided_middle_ready {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i k p : ℕ} (hi : 3073 ≤ i) (hk : middleFirstBin i ≤ k) (ht : k < firstBin i)
    (hp : p ∈ primeBin (meshCut z i (k+1)) (meshCut z i k)) :
    UpperHeightReady (p:ℝ) ((k-1024)/32) (middleDepth i k) := by
  have hmin := (middle_first_bounds i).1.trans hk
  have hbranch := log_scale_above_mesh hz (show 0 < i by omega) (show 0 < k+1 by omega)
    (mem_primeBin.mp hp).2.1
  have he : k-1024+1025=k+1 := by omega
  have transfer (n m : ℕ) (hm : m ≤ i)
      (hrow : (k-1024+1025)*upperHeight n ((k-1024)/32) ≤ m*9600016) :
      UpperHeightReady (p:ℝ) ((k-1024)/32) n := by
    rw [he] at hrow
    have hrow' : ((k+1:ℕ):ℝ)*(upperHeight n ((k-1024)/32):ℝ) ≤ (m:ℝ)*9600016 := by
      exact_mod_cast hrow
    have hl : (m:ℝ)*9600016 ≤ (i:ℝ)*Real.log z :=
      mul_le_mul (by exact_mod_cast hm) hlog (by norm_num) (Nat.cast_nonneg _)
    exact le_of_mul_le_mul_left (hrow'.trans (hl.trans hbranch.2)) (by positivity)
  by_cases h4 : k < 16096
  · have hi4 : 4230 ≤ i := by
      by_contra! h
      unfold middleFirstBin at hk
      simp only [if_neg (not_le.mpr h)] at hk
      split at hk
      · omega
      · split at hk <;> omega
    simpa only [middleDepth,if_pos h4] using
      transfer 4 4230 hi4 (height_row_13952 (by omega) (by omega))
  by_cases h3 : 3200 ≤ i
  · have ht3 : k < 17568 := by simpa only [firstBin,if_pos h3] using ht
    simp only [middleDepth,if_neg h4,if_pos h3]
    by_cases hi3 : 3308 ≤ i
    · exact transfer 3 3308 hi3 (height_row_15072 (by omega) (by omega))
    · have hk3 : 17024 ≤ k := by
        simpa only [middleFirstBin,if_neg (show ¬4230 ≤ i by omega),if_neg hi3,if_pos h3] using hk
      exact transfer 3 3200 h3 (height_row_16000 (by omega) (by omega))
  · have hk2 : 17696 ≤ k := by
      simpa only [middleFirstBin,if_neg (show ¬4230 ≤ i by omega),
        if_neg (show ¬3308 ≤ i by omega),if_neg h3] using hk
    have ht2 : k < 17792 := by simpa only [firstBin,if_neg h3] using ht
    simpa only [middleDepth,if_neg h4,if_neg h3] using
      transfer 2 3073 hi (height_row_16672 (by omega) (by omega))

theorem divided_middle_main_sign {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i k p : ℕ} (hi : 3073 ≤ i) (hk : middleFirstBin i ≤ k) (ht : k < firstBin i)
    (hp : p ∈ primeBin (meshCut z i (k+1)) (meshCut z i k)) :
    scaledMain D p (extendedUpper (middleDepth i k) p ((k-1024)/32)) ≤ upper (k-1024) ∧
      SieveUpper (strictSievePrimes (p:ℝ)) (extendedUpper (middleDepth i k) p ((k-1024)/32)) := by
  have hp₁ : (1:ℝ) < p := by exact_mod_cast (mem_primeBin.mp hp).1.one_lt
  have hr := divided_middle_ready hz hlog hi hk ht hp
  have hmin := (middle_first_bounds i).1.trans hk
  by_cases h4 : k < 16096
  · simp only [middleDepth,if_pos h4] at hr ⊢
    exact sweeps_grid_4 hp₁ hr (by omega) (by omega)
  by_cases h3 : 3200 ≤ i
  · have ht3 : k < 17568 := by simpa only [firstBin,if_pos h3] using ht
    simp only [middleDepth,if_neg h4,if_pos h3] at hr ⊢
    exact sweeps_grid_3 hp₁ hr (by omega) (by omega)
  · have hk2 : 17696 ≤ k := by
      simpa only [middleFirstBin,if_neg (show ¬4230 ≤ i by omega),
        if_neg (show ¬3308 ≤ i by omega),if_neg h3] using hk
    have ht2 : k < 17792 := by simpa only [firstBin,if_neg h3] using ht
    simp only [middleDepth,if_neg h4,if_neg h3] at hr ⊢
    exact sweeps_grid_2 hp₁ hr (by omega) (by omega)

theorem divided_middle_budget {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i k p : ℕ} (hi : 3073 ≤ i) (hk : middleFirstBin i ≤ k) (ht : k < firstBin i)
    (hp : p ∈ primeBin (meshCut z i (k+1)) (meshCut z i k)) :
    fullNorm p (extendedUpper (middleDepth i k) p ((k-1024)/32)) ≤
      24026482365*dividedLevel z i p*sieveV p/10^24 := by
  have hlo : 14976 ≤ k := (middle_first_bounds i).1.trans hk
  have hhi : k < 17792 := ht.trans_le (first_bin_bounds i).2
  have hp₁ : (1:ℝ) < p := by exact_mod_cast (mem_primeBin.mp hp).1.one_lt
  have hn : middleDepth i k ≤ 4 := by
    unfold middleDepth
    split
    · decide
    · split <;> decide
  have hb : sweepBudget (middleDepth i k) ≤ 24026482365 := by
    unfold middleDepth
    split
    · change (15+390*(15+390*(15+390*(15+390*1))):ℝ) ≤ 24026482365
      norm_num
    · split
      · change (15+390*(15+390*(15+390*1)):ℝ) ≤ 24026482365
        norm_num
      · change (15+390*(15+390*1):ℝ) ≤ 24026482365
        norm_num
  have hm := extended_upper_norm hn hp₁ (divided_middle_ready hz hlog hi hk ht hp)
    (by omega) (by omega)
  have hscale : (((k-1024)/32:ℕ):ℝ)/32 ≤ (((k-1024:ℕ):ℝ))/1024 := by
    have hn := Nat.div_mul_le_self (k-1024) 32
    have hr : (((k-1024)/32:ℕ):ℝ)*32 ≤ ((k-1024:ℕ):ℝ) := by exact_mod_cast hn
    linarith only [hr]
  have hlev := (Real.rpow_le_rpow_of_exponent_le hp₁.le hscale).trans
    (divided_level_above_grid hz (show 0 < i by omega) (show 1024 ≤ k by omega) hp)
  calc
    _ ≤ sweepBudget (middleDepth i k)*sweepScale p ((k-1024)/32) := hm
    _ ≤ 24026482365*sweepScale p ((k-1024)/32) :=
      mul_le_mul_of_nonneg_right hb (sweepScale_nonneg hp₁ _)
    _ ≤ _ := by
      unfold sweepScale
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlev
        (by norm_num : (0:ℝ) ≤ 24026482365)) (sieveV_pos (p:ℝ)).le
      convert div_le_div_of_nonneg_right hmul (by norm_num : (0:ℝ) ≤ 10^24) using 1
      ring

end
end TwinJacobsthal.Pass142

import TwinJacobsthal.Pass143RefinedSweeps
import TwinJacobsthal.Pass142Divided

namespace TwinJacobsthal.Pass143
open Pass126 Pass127 Pass128 Pass137 Pass138 Pass139 Pass140 Pass142 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 2500000

def refinedFirstBin (i : ℕ) : ℕ :=
  if 4263 ≤ i then 14688 else if 3200 ≤ i then middleFirstBin i else 17280

def refinedDepth (i : ℕ) : ℕ := if 4263 ≤ i then 4 else 2

theorem refined_first_bounds (i : ℕ) :
    14688 ≤ refinedFirstBin i ∧ refinedFirstBin i ≤ middleFirstBin i := by
  unfold refinedFirstBin
  by_cases h : 4263 ≤ i
  · rw [if_pos h, middleFirstBin,if_pos (show 4230 ≤ i by omega)]
    decide
  · rw [if_neg h]
    by_cases h' : 3200 ≤ i
    · rw [if_pos h']
      exact ⟨(show 14688 ≤ 14976 by decide).trans (middle_first_bounds i).1,le_rfl⟩
    · rw [if_neg h',middleFirstBin,if_neg (show ¬4230 ≤ i by omega),
        if_neg (show ¬3308 ≤ i by omega),if_neg h']
      decide

private theorem refined_divided_row {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i k p : ℕ} (hi : 3073 ≤ i) (hk : refinedFirstBin i ≤ k) (ht : k < middleFirstBin i)
    (hp : p ∈ primeBin (meshCut z i (k+1)) (meshCut z i k)) :
    D+refinedIterExcess (refinedDepth i) ((k-1024)/32) ≤ upper (k-1024) ∧
      UpperHeightReady (p:ℝ) ((k-1024)/32) (refinedDepth i) := by
  have hmin := (refined_first_bounds i).1.trans hk
  have hb := log_scale_above_mesh hz (show 0 < i by omega) (show 0 < k+1 by omega)
    (mem_primeBin.mp hp).2.1
  have he : k-1024+1025=k+1 := by omega
  have transfer (n m : ℕ) (hm : m ≤ i)
      (hrow : (k-1024+1025)*upperHeight n ((k-1024)/32) ≤ m*9600016) :
      UpperHeightReady (p:ℝ) ((k-1024)/32) n := by
    rw [he] at hrow
    have hr : ((k+1:ℕ):ℝ)*(upperHeight n ((k-1024)/32):ℝ) ≤ (m:ℝ)*9600016 := by
      exact_mod_cast hrow
    have hl : (m:ℝ)*9600016 ≤ (i:ℝ)*Real.log z :=
      mul_le_mul (by exact_mod_cast hm) hlog (by norm_num) (Nat.cast_nonneg _)
    exact le_of_mul_le_mul_left (hr.trans (hl.trans hb.2)) (by positivity)
  by_cases h4 : 4263 ≤ i
  · have ht' : k < 14976 := by simpa only [middleFirstBin,if_pos (show 4230 ≤ i by omega)] using ht
    have h := sharpened_row_4 (j:=k-1024) (by omega) (by omega)
    simp only [refinedDepth,if_pos h4]
    exact ⟨h.1,transfer 4 4263 h4 h.2⟩
  · have h2 : ¬ 3200 ≤ i := by
      intro h
      have hk' : middleFirstBin i ≤ k := by simpa only [refinedFirstBin,if_neg h4,if_pos h] using hk
      omega
    have hk' : 17280 ≤ k := by simpa only [refinedFirstBin,if_neg h4,if_neg h2] using hk
    have ht' : k < 17696 := by
      simpa only [middleFirstBin,if_neg (show ¬4230 ≤ i by omega),
        if_neg (show ¬3308 ≤ i by omega),if_neg h2] using ht
    have h := sharpened_row_2 (j:=k-1024) (by omega) (by omega)
    simp only [refinedDepth,if_neg h4]
    exact ⟨h.1,transfer 2 3073 hi h.2⟩

theorem refined_divided_main_budget {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i k p : ℕ} (hi : 3073 ≤ i) (hk : refinedFirstBin i ≤ k) (ht : k < middleFirstBin i)
    (hp : p ∈ primeBin (meshCut z i (k+1)) (meshCut z i k)) :
    let w := extendedUpper (refinedDepth i) p ((k-1024)/32)
    scaledMain D p w ≤ upper (k-1024) ∧ SieveUpper (strictSievePrimes (p:ℝ)) w ∧
      fullNorm p w ≤ 24026482365*dividedLevel z i p*sieveV p/10^24 := by
  have hlo : 14688 ≤ k := (refined_first_bounds i).1.trans hk
  have hhi : k < 17792 := ht.trans_le ((middle_first_bounds i).2.trans (first_bin_bounds i).2)
  have hp₁ : (1:ℝ) < p := by exact_mod_cast (mem_primeBin.mp hp).1.one_lt
  have hn : refinedDepth i ≤ 4 := by unfold refinedDepth; split <;> decide
  have h := refined_divided_row hz hlog hi hk ht hp
  have hm := refined_upper_main hn hp₁ h.2 (by omega) (by omega)
  have hs := (extended_upper_main_sign hn hp₁ h.2 (by omega) (by omega)).2
  have hrow := (Nat.cast_le (α:=ℝ)).mpr h.1
  dsimp only
  refine ⟨hm.trans (by simpa only [Nat.cast_add] using hrow),hs,?_⟩
  have hb : sweepBudget (refinedDepth i) ≤ 24026482365 := by
    unfold refinedDepth
    split
    · change (15+390*(15+390*(15+390*(15+390*1))):ℝ) ≤ 24026482365
      norm_num
    · change (15+390*(15+390*1):ℝ) ≤ 24026482365
      norm_num
  have hf := extended_upper_norm hn hp₁ h.2 (by omega) (by omega)
  have hscale : (((k-1024)/32:ℕ):ℝ)/32 ≤ (((k-1024:ℕ):ℝ))/1024 := by
    have hd := Nat.div_mul_le_self (k-1024) 32
    have hr : (((k-1024)/32:ℕ):ℝ)*32 ≤ ((k-1024:ℕ):ℝ) := by exact_mod_cast hd
    linarith only [hr]
  have hlev := (Real.rpow_le_rpow_of_exponent_le hp₁.le hscale).trans
    (divided_level_above_grid hz (show 0 < i by omega) (show 1024 ≤ k by omega) hp)
  calc
    _ ≤ sweepBudget (refinedDepth i)*sweepScale p ((k-1024)/32) := hf
    _ ≤ 24026482365*sweepScale p ((k-1024)/32) :=
      mul_le_mul_of_nonneg_right hb (Pass142.sweepScale_nonneg hp₁ _)
    _ ≤ _ := by
      unfold sweepScale
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlev
        (by norm_num : (0:ℝ) ≤ 24026482365)) (sieveV_pos (p:ℝ)).le
      convert div_le_div_of_nonneg_right hmul (by norm_num : (0:ℝ) ≤ 10^24) using 1
      ring

end
end TwinJacobsthal.Pass143

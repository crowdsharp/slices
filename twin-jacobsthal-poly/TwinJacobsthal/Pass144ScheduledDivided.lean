import TwinJacobsthal.Pass144ScheduleData
import TwinJacobsthal.Pass144Budget
import TwinJacobsthal.Pass143RefinedDivided

namespace TwinJacobsthal.Pass144
open Pass126 Pass127 Pass128 Pass137 Pass138 Pass139 Pass143 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 3000000

def scheduledFirstBin (i : ℕ) : ℕ :=
  if 4374 ≤ i then 14560
  else if 4263 ≤ i then 14688
  else if 4230 ≤ i then 14784
  else if 3308 ≤ i then 15744
  else if 3200 ≤ i then 16224
  else 16992

theorem scheduled_first_bounds (i : ℕ) :
    14560 ≤ scheduledFirstBin i ∧ scheduledFirstBin i ≤ refinedFirstBin i := by
  by_cases h4 : 4374 ≤ i
  · simp [scheduledFirstBin,refinedFirstBin,h4,show 4263 ≤ i by omega]
  by_cases hm : 4263 ≤ i
  · simp [scheduledFirstBin,refinedFirstBin,h4,hm]
  by_cases h3 : 4230 ≤ i
  · simp [scheduledFirstBin,refinedFirstBin,Pass142.middleFirstBin,h4,hm,h3,
      show 3200 ≤ i by omega]
  by_cases h2 : 3308 ≤ i
  · simp [scheduledFirstBin,refinedFirstBin,Pass142.middleFirstBin,h4,hm,h3,h2,
      show 3200 ≤ i by omega]
  by_cases h1 : 3200 ≤ i
  · simp [scheduledFirstBin,refinedFirstBin,Pass142.middleFirstBin,h4,hm,h3,h2,h1]
  · simp [scheduledFirstBin,refinedFirstBin,h4,hm,h3,h2,h1]

def scheduledPlan (i : ℕ) : SweepSchedule :=
  if 4374 ≤ i then plan4
  else if 4230 ≤ i then plan3
  else if 3308 ≤ i then plan2
  else if 3200 ≤ i then plan1
  else plan0

def scheduledDepth (i j : ℕ) : ℕ :=
  if 4374 ≤ i then 4
  else if 4230 ≤ i then 5
  else if 3200 ≤ i then 3
  else plan0Depth j

theorem scheduledDepth_le (i j : ℕ) : scheduledDepth i j ≤ 5 := by
  unfold scheduledDepth plan0Depth
  split <;> try decide
  split <;> try decide
  split <;> try decide
  split <;> decide

private theorem certified_plan (i j : ℕ) : (scheduledPlan i).Certified (scheduledDepth i j) := by
  by_cases h4 : 4374 ≤ i
  · simpa only [scheduledPlan,scheduledDepth,if_pos h4] using plan4_certified
  by_cases h3 : 4230 ≤ i
  · simpa only [scheduledPlan,scheduledDepth,if_neg h4,if_pos h3] using plan3_certified
  by_cases h2 : 3308 ≤ i
  · simpa only [scheduledPlan,scheduledDepth,if_neg h4,if_neg h3,if_pos h2,
      if_pos (show 3200 ≤ i by omega)] using plan2_certified
  by_cases h1 : 3200 ≤ i
  · simpa only [scheduledPlan,scheduledDepth,if_neg h4,if_neg h3,if_neg h2,if_pos h1] using
      plan1_certified
  simp only [scheduledPlan,scheduledDepth,if_neg h4,if_neg h3,if_neg h2,if_neg h1]
  have hd : plan0Depth j ≤ 5 := by unfold plan0Depth; split <;> decide
  exact ⟨fun n hn => plan0_certified.lowerEnd n (hn.trans_le hd),
    fun n hn => plan0_certified.upperEnd n (hn.trans_le hd),
    fun n hn => plan0_certified.lowerStep n (hn.trans_le hd),
    fun n hn => plan0_certified.upperStep n (hn.trans_le hd)⟩

private theorem scheduled_divided_row {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i k p : ℕ} (hi : 3073 ≤ i) (hk : scheduledFirstBin i ≤ k) (ht : k < refinedFirstBin i)
    (hp : p ∈ primeBin (meshCut z i (k+1)) (meshCut z i k)) :
    let j := k-1024
    let S := scheduledPlan i
    let n := scheduledDepth i j
    D+(S.upperData n (j/32)).1 ≤ upper j ∧ UpperReady S (p:ℝ) n (j/32) := by
  have hmin := (scheduled_first_bounds i).1.trans hk
  have hb := log_scale_above_mesh hz (show 0 < i by omega) (show 0 < k+1 by omega)
    (mem_primeBin.mp hp).2.1
  have he : k-1024+1025=k+1 := by omega
  have lift_row (S : SweepSchedule) (n m : ℕ) (hm : m ≤ i)
      (hrow : (k-1024+1025)*(S.upperData n ((k-1024)/32)).2 ≤ m*9600016) :
      UpperReady S (p:ℝ) n ((k-1024)/32) := by
    rw [he] at hrow
    have h : ((k+1:ℕ):ℝ)*((S.upperData n ((k-1024)/32)).2:ℝ) ≤ (m:ℝ)*9600016 := by
      exact_mod_cast hrow
    have hl : (m:ℝ)*9600016 ≤ (i:ℝ)*Real.log z :=
      mul_le_mul (by exact_mod_cast hm) hlog (by norm_num) (Nat.cast_nonneg _)
    exact le_of_mul_le_mul_left (h.trans (hl.trans hb.2)) (by positivity)
  dsimp only
  by_cases h4 : 4374 ≤ i
  · have hlo : 14560 ≤ k := by simpa only [scheduledFirstBin,if_pos h4] using hk
    have hhi : k < 14688 := by
      simpa only [refinedFirstBin,if_pos (show 4263 ≤ i by omega)] using ht
    simp only [scheduledPlan,scheduledDepth,if_pos h4]
    have h := grid_row_4 (j:=k-1024) (by omega) (by omega)
    exact ⟨h.1,lift_row plan4 4 4374 h4 h.2⟩
  by_cases hm : 4263 ≤ i
  · have hlo : 14688 ≤ k := by simpa only [scheduledFirstBin,if_neg h4,if_pos hm] using hk
    have hhi : k < 14688 := by simpa only [refinedFirstBin,if_pos hm] using ht
    omega
  by_cases h3 : 4230 ≤ i
  · have hlo : 14784 ≤ k := by simpa only [scheduledFirstBin,if_neg h4,if_neg hm,if_pos h3] using hk
    have hhi : k < 14976 := by
      simpa only [refinedFirstBin,Pass142.middleFirstBin,if_neg hm,if_pos h3,
        if_pos (show 3200 ≤ i by omega)] using ht
    simp only [scheduledPlan,scheduledDepth,if_neg h4,if_pos h3]
    have h := grid_row_3 (j:=k-1024) (by omega) (by omega)
    exact ⟨h.1,lift_row plan3 5 4230 h3 h.2⟩
  by_cases h2 : 3308 ≤ i
  · have hlo : 15744 ≤ k := by
      simpa only [scheduledFirstBin,if_neg h4,if_neg hm,if_neg h3,if_pos h2] using hk
    have hhi : k < 16096 := by
      simpa only [refinedFirstBin,Pass142.middleFirstBin,if_neg hm,if_neg h3,if_pos h2,
        if_pos (show 3200 ≤ i by omega)] using ht
    simp only [scheduledPlan,scheduledDepth,if_neg h4,if_neg h3,if_pos h2,
      if_pos (show 3200 ≤ i by omega)]
    have h := grid_row_2 (j:=k-1024) (by omega) (by omega)
    exact ⟨h.1,lift_row plan2 3 3308 h2 h.2⟩
  by_cases h1 : 3200 ≤ i
  · have hlo : 16224 ≤ k := by
      simpa only [scheduledFirstBin,if_neg h4,if_neg hm,if_neg h3,if_neg h2,if_pos h1] using hk
    have hhi : k < 17024 := by
      simpa only [refinedFirstBin,Pass142.middleFirstBin,if_neg hm,if_neg h3,if_neg h2,if_pos h1] using ht
    simp only [scheduledPlan,scheduledDepth,if_neg h4,if_neg h3,if_neg h2,if_pos h1]
    have h := grid_row_1 (j:=k-1024) (by omega) (by omega)
    exact ⟨h.1,lift_row plan1 3 3200 h1 h.2⟩
  · have hlo : 16992 ≤ k := by
      simpa only [scheduledFirstBin,if_neg h4,if_neg hm,if_neg h3,if_neg h2,if_neg h1] using hk
    have hhi : k < 17280 := by simpa only [refinedFirstBin,if_neg hm,if_neg h1] using ht
    simp only [scheduledPlan,scheduledDepth,if_neg h4,if_neg h3,if_neg h2,if_neg h1]
    have h := grid_row_0 (j:=k-1024) (by omega) (by omega)
    exact ⟨h.1,lift_row plan0 (plan0Depth (k-1024)) 3073 hi h.2⟩

theorem scheduled_divided_main_budget {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i k p : ℕ} (hi : 3073 ≤ i) (hk : scheduledFirstBin i ≤ k) (ht : k < refinedFirstBin i)
    (hp : p ∈ primeBin (meshCut z i (k+1)) (meshCut z i k)) :
    let j := k-1024
    let w := scheduledUpper (scheduledPlan i) (scheduledDepth i j) p (j/32)
    scaledMain D p w ≤ upper j ∧ SieveUpper (strictSievePrimes (p:ℝ)) w ∧
      fullNorm p w ≤ 110000000000000000000000000*dividedLevel z i p*sieveV p/10^40 := by
  have hlo : 14560 ≤ k := (scheduled_first_bounds i).1.trans hk
  have hhi : k < 17792 := ht.trans_le
    ((refined_first_bounds i).2.trans ((Pass142.middle_first_bounds i).2.trans (Pass140.first_bin_bounds i).2))
  have hp₁ : (1:ℝ) < p := by exact_mod_cast (mem_primeBin.mp hp).1.one_lt
  have h := scheduled_divided_row hz hlog hi hk ht hp
  have hcert := certified_plan i (k-1024)
  have hs := scheduled_upper_main_sign hcert le_rfl hp₁ h.2 (by omega) (by omega)
  have hrow := (Nat.cast_le (α:=ℝ)).mpr h.1
  dsimp only
  refine ⟨hs.1.trans (by simpa only [Nat.cast_add] using hrow),hs.2,?_⟩
  have hnorm := scheduled_upper_norm hcert le_rfl hp₁ h.2 (by omega) (by omega)
  have hlev₁ : (((k-1024)/32:ℕ):ℝ)/32 ≤ (((k-1024:ℕ):ℝ))/1024 := by
    have hr : (((k-1024)/32:ℕ):ℝ)*32 ≤ ((k-1024:ℕ):ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (k-1024) 32
    linarith only [hr]
  have hlev := (Real.rpow_le_rpow_of_exponent_le hp₁.le hlev₁).trans
    (Pass138.divided_level_above_grid hz (show 0 < i by omega) (show 1024 ≤ k by omega) hp)
  calc
    _ ≤ scheduleBudget (scheduledDepth i (k-1024))*scheduleScale p ((k-1024)/32) := hnorm
    _ ≤ 110000000000000000000000000*scheduleScale p ((k-1024)/32) :=
      mul_le_mul_of_nonneg_right (scheduleBudget_le_five (scheduledDepth_le i (k-1024)))
        (scheduleScale_nonneg hp₁ _)
    _ ≤ _ := by
      unfold scheduleScale
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlev
        (by norm_num : (0:ℝ) ≤ 110000000000000000000000000)) (sieveV_pos (p:ℝ)).le
      convert div_le_div_of_nonneg_right hmul (by norm_num : (0:ℝ) ≤ 10^40) using 1
      ring

end
end TwinJacobsthal.Pass144

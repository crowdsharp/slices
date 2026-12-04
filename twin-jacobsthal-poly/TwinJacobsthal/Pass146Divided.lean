import TwinJacobsthal.Pass146ScheduleData
import TwinJacobsthal.Pass146Budget
import TwinJacobsthal.Pass145MediumDivided

namespace TwinJacobsthal.Pass146
open Pass126 Pass127 Pass128 Pass137 Pass138 Pass139 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 3000000

def sweepFirstBin : ℕ := 12288

theorem sweep_height_ready {z : ℝ} {i : ℕ} (hi : 3073 ≤ i) (hlog : 9600016 ≤ Real.log z) (j : ℕ) :
    (3073:ℝ)*(sweepParentHeight j:ℝ) ≤ (i:ℝ)*Real.log z := by
  have h : (sweepParentHeight j:ℝ) ≤ 9600016 :=
    (Nat.cast_le (α:=ℝ)).mpr (sweepParentHeight_le j)
  exact mul_le_mul (by exact_mod_cast hi) (h.trans hlog) (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem sweep_divided_main_budget {z : ℝ} (hz : 1 < z) {i k p : ℕ}
    (hi : 0 < i) (hk : sweepFirstBin ≤ k) (ht : k < Pass145.mediumFirstBin)
    (hlog : (3073:ℝ)*(sweepParentHeight (k-1024):ℝ) ≤ (i:ℝ)*Real.log z)
    (hp : p ∈ primeBin (meshCut z i (k+1)) (meshCut z i k)) :
    let j := k-1024
    let w := scheduledUpper plan (sweepDepth j) p (j/32)
    scaledMain D p w ≤ upper j ∧ SieveUpper (strictSievePrimes (p:ℝ)) w ∧
      fullNorm p w ≤ (3*10^62)*dividedLevel z i p*sieveV p/10^76 := by
  have hlo : 12288 ≤ k := hk
  have hhi : k < 13280 := ht
  have hp₁ : (1:ℝ) < p := by exact_mod_cast (mem_primeBin.mp hp).1.one_lt
  have h := grid_row (j:=k-1024) (by omega) (by omega)
  have he : k-1024+1025=k+1 := by omega
  have hb := log_scale_above_mesh hz (show 0 < i by omega) (show 0 < k+1 by omega)
    (mem_primeBin.mp hp).2.1
  have hr : ((k+1:ℕ):ℝ)*((plan.upperData (sweepDepth (k-1024)) ((k-1024)/32)).2:ℝ) ≤
      3073*(sweepParentHeight (k-1024):ℝ) := by
    have hh := h.2
    rw [he] at hh
    exact_mod_cast hh
  have hready : UpperReady plan (p:ℝ) (sweepDepth (k-1024)) ((k-1024)/32) :=
    le_of_mul_le_mul_left (hr.trans (hlog.trans hb.2)) (by positivity)
  have hs := scheduled_upper_main_sign plan_certified (sweepDepth_le _) hp₁ hready (by omega) (by omega)
  have hrow := (Nat.cast_le (α:=ℝ)).mpr h.1
  dsimp only
  refine ⟨hs.1.trans (by simpa only [Nat.cast_add] using hrow),hs.2,?_⟩
  have hnorm := scheduled_upper_norm plan_certified (sweepDepth_le _) hp₁ hready (by omega) (by omega)
  have hlev₁ : (((k-1024)/32:ℕ):ℝ)/32 ≤ (((k-1024:ℕ):ℝ))/1024 := by
    have hr : (((k-1024)/32:ℕ):ℝ)*32 ≤ ((k-1024:ℕ):ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (k-1024) 32
    linarith only [hr]
  have hlev := (Real.rpow_le_rpow_of_exponent_le hp₁.le hlev₁).trans
    (divided_level_above_grid hz (show 0 < i by omega) (show 1024 ≤ k by omega) hp)
  calc
    _ ≤ scheduleBudget (sweepDepth (k-1024))*scheduleScale p ((k-1024)/32) := hnorm
    _ ≤ (3*10^62)*scheduleScale p ((k-1024)/32) :=
      mul_le_mul_of_nonneg_right (scheduleBudget_le_thirteen (sweepDepth_le _))
        (scheduleScale_nonneg hp₁ _)
    _ ≤ _ := by
      unfold scheduleScale
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlev
        (by norm_num : (0:ℝ) ≤ (3*10^62))) (sieveV_pos (p:ℝ)).le
      convert div_le_div_of_nonneg_right hmul (by norm_num : (0:ℝ) ≤ 10^76) using 1
      ring

end
end TwinJacobsthal.Pass146

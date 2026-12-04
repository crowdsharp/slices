import TwinJacobsthal.Pass145ScheduleData
import TwinJacobsthal.Pass145Budget
import TwinJacobsthal.Pass144ScheduledDivided

namespace TwinJacobsthal.Pass145
open Pass126 Pass127 Pass128 Pass137 Pass138 Pass139 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 3000000

def mediumFirstBin : ℕ := 13280

theorem medium_first_bounds (i : ℕ) :
    13280 ≤ mediumFirstBin ∧ mediumFirstBin ≤ Pass144.scheduledFirstBin i := by
  exact ⟨le_rfl,(show 13280 ≤ 14560 by decide).trans (Pass144.scheduled_first_bounds i).1⟩

theorem scheduled_first_upper (i : ℕ) : Pass144.scheduledFirstBin i ≤ 16992 := by
  unfold Pass144.scheduledFirstBin
  split <;> try decide
  split <;> try decide
  split <;> try decide
  split <;> try decide
  split <;> decide

theorem medium_height_ready {z : ℝ} (hlog : 9600016 ≤ Real.log z) (j : ℕ) :
    (mediumParentHeight j:ℝ) ≤ Real.log z :=
  ((Nat.cast_le (α:=ℝ)).mpr (mediumParentHeight_le j)).trans hlog

theorem medium_divided_main_budget {z : ℝ} (hz : 1 < z) {i k p : ℕ}
    (hlog : (mediumParentHeight (k-1024):ℝ) ≤ Real.log z) (hi : 3073 ≤ i) (hk : mediumFirstBin ≤ k) (ht : k < Pass144.scheduledFirstBin i)
    (hp : p ∈ primeBin (meshCut z i (k+1)) (meshCut z i k)) :
    let j := k-1024
    let w := scheduledUpper plan0 (mediumDepth j) p (j/32)
    scaledMain D p w ≤ upper j ∧ SieveUpper (strictSievePrimes (p:ℝ)) w ∧
      fullNorm p w ≤ 5600000000000000000000*dividedLevel z i p*sieveV p/10^40 := by
  have hlo : 13280 ≤ k := hk
  have hhi : k < 16992 := ht.trans_le (scheduled_first_upper i)
  have hp₁ : (1:ℝ) < p := by exact_mod_cast (mem_primeBin.mp hp).1.one_lt
  have h := grid_row_0 (j:=k-1024) (by omega) (by omega)
  have he : k-1024+1025=k+1 := by omega
  have hb := log_scale_above_mesh hz (show 0 < i by omega) (show 0 < k+1 by omega)
    (mem_primeBin.mp hp).2.1
  have hr : ((k+1:ℕ):ℝ)*((plan0.upperData (mediumDepth (k-1024)) ((k-1024)/32)).2:ℝ) ≤
      3073*(mediumParentHeight (k-1024):ℝ) := by
    have hh := h.2
    rw [he] at hh
    exact_mod_cast hh
  have hroot : (3073:ℝ)*(mediumParentHeight (k-1024):ℝ) ≤ (i:ℝ)*Real.log z :=
    mul_le_mul (by exact_mod_cast hi) hlog (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hready : UpperReady plan0 (p:ℝ) (mediumDepth (k-1024)) ((k-1024)/32) :=
    le_of_mul_le_mul_left (hr.trans (hroot.trans hb.2)) (by positivity)
  have hs := scheduled_upper_main_sign plan0_certified (mediumDepth_le _) hp₁ hready (by omega) (by omega)
  have hrow := (Nat.cast_le (α:=ℝ)).mpr h.1
  dsimp only
  refine ⟨hs.1.trans (by simpa only [Nat.cast_add] using hrow),hs.2,?_⟩
  have hnorm := scheduled_upper_norm plan0_certified (mediumDepth_le _) hp₁ hready (by omega) (by omega)
  have hlev₁ : (((k-1024)/32:ℕ):ℝ)/32 ≤ (((k-1024:ℕ):ℝ))/1024 := by
    have hr : (((k-1024)/32:ℕ):ℝ)*32 ≤ ((k-1024:ℕ):ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (k-1024) 32
    linarith only [hr]
  have hlev := (Real.rpow_le_rpow_of_exponent_le hp₁.le hlev₁).trans
    (divided_level_above_grid hz (show 0 < i by omega) (show 1024 ≤ k by omega) hp)
  calc
    _ ≤ scheduleBudget (mediumDepth (k-1024))*Pass144.scheduleScale p ((k-1024)/32) := hnorm
    _ ≤ 5600000000000000000000*Pass144.scheduleScale p ((k-1024)/32) :=
      mul_le_mul_of_nonneg_right (scheduleBudget_le_six (mediumDepth_le _))
        (Pass144.scheduleScale_nonneg hp₁ _)
    _ ≤ _ := by
      unfold Pass144.scheduleScale
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlev
        (by norm_num : (0:ℝ) ≤ 5600000000000000000000)) (sieveV_pos (p:ℝ)).le
      convert div_le_div_of_nonneg_right hmul (by norm_num : (0:ℝ) ≤ 10^40) using 1
      ring

end
end TwinJacobsthal.Pass145

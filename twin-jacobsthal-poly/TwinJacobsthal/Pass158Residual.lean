import TwinJacobsthal.Pass158BlockData
import TwinJacobsthal.Pass157InitialCount

namespace TwinJacobsthal.Pass158
open Pass129 Pass153 Pass126 Pass127 Pass128 Pass138 Pass139 Pass146 Pass157 Pass102.DPMesh
noncomputable section
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

/-- For the rows with no stored ceiling certificate, use the carried Pass157
weights and charge their certified excess to the root main term. -/
def residualWeights (z : ℝ) (i p : ℕ) : Finset ℕ → ℚ :=
  let b := meshIndex z i p/32
  if b < 210 then (strictSeed p (Pass146.shortLevel p (b-32))).upper.weights
  else scheduledUpper plan 13 p (b-32)

def childWeights (z : ℝ) (i p : ℕ) : Finset ℕ → ℚ :=
  Pass147.initialUpper z i (residualWeights z i) p

def debit (k : ℕ) : ℕ :=
  if Pass147.gapIndex k then blockDebit (k/8) else 0

private theorem residual_at {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i k p : ℕ} (hi : 4402 ≤ i) (hk : Pass147.gapIndex k)
    (hp : p ∈ primeBin (meshCut z i (k+1)) (meshCut z i k)) :
    scaledMain D p (residualWeights z i p) ≤ (upper (k-1024):ℝ)+debit k ∧
      SieveUpper (strictSievePrimes (p:ℝ)) (residualWeights z i p) ∧
      fullNorm p (residualWeights z i p) ≤ dividedLevel z i p*sieveV p/10^13 := by
  let b := k/32
  let t := k/8
  have hb : 203 ≤ b ∧ b < 384 := by
    obtain ⟨hl, hu⟩ := hk
    dsimp [b]
    omega
  have hidx := fine_index_eq hz (show 0 < i by omega) (show 0 < k from lt_of_lt_of_le (by decide) hk.1) hp
  have hb8 : 812 ≤ t ∧ t < 1536 := by
    obtain ⟨hl, hu⟩ := hk
    dsimp [t]
    omega
  have hbt : t/4 = b := by dsimp [b,t]; omega
  have hr := log_scale_above_mesh hz (show 0 < i by omega) (show 0 < k+1 by omega)
    (mem_primeBin.mp hp).2.1
  have hheight := block_height hb8.1 hb8.2
  rw [hbt] at hheight
  let H := max (Pass156.refinedPlan.upperData 13 (b-32)).2 (plan.upperData 13 (b-32)).2
  have hcasts : ((8*(t+1):ℕ):ℝ)*(H:ℝ) ≤ 4402*9600016 := by exact_mod_cast hheight
  have hroot : (4402:ℝ)*9600016 ≤ (i:ℝ)*Real.log z :=
    mul_le_mul (by exact_mod_cast hi) hlog (by norm_num) (Nat.cast_nonneg _)
  have hmax : (H:ℝ) ≤ Real.log (p:ℝ) := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (8*(t+1):ℕ) by positivity)
    have hu : ((k+1:ℕ):ℝ) ≤ (8*(t+1):ℕ) := by exact_mod_cast (show k+1 ≤ 8*(t+1) by dsimp [t]; omega)
    exact hcasts.trans (hroot.trans (hr.2.trans (mul_le_mul_of_nonneg_right hu hr.1.le)))
  have hready : (plan.upperData 13 (b-32)).2 ≤ Real.log (p:ℝ) :=
    ((Nat.cast_le (α:=ℝ)).mpr (le_max_right _ _)).trans hmax
  have hready' : (Pass156.refinedPlan.upperData 13 (b-32)).2 ≤ Real.log (p:ℝ) :=
    ((Nat.cast_le (α:=ℝ)).mpr (le_max_left _ _)).trans hmax
  have hp₁ : (1:ℝ) < p := by exact_mod_cast (mem_primeBin.mp hp).1.one_lt
  have hcost := block_bound hb8.1 hb8.2 hk.1
    (show 8*t ≤ k by dsimp [t]; omega) (show k < 8*(t+1) by dsimp [t]; omega)
  rw [hbt] at hcost
  have hcostR : (D:ℝ)+residualExcess b ≤ (upper (k-1024):ℝ)+debit k := by
    rw [debit, if_pos hk]
    simpa only [Nat.cast_add,t] using (Nat.cast_le (α:=ℝ)).mpr hcost
  let w := residualWeights z i p
  let C := (3:ℝ)*10^62
  have cert : scaledMain D p w ≤ (D:ℝ)+residualExcess b ∧
      SieveUpper (strictSievePrimes (p:ℝ)) w ∧ fullNorm p w ≤ C*scheduleScale p (b-32) := by
    have hw : w = if b < 210 then (strictSeed p (Pass146.shortLevel p (b-32))).upper.weights
        else scheduledUpper plan 13 p (b-32) := by
      simp only [w,residualWeights,hidx,b]
    by_cases hsmall : b < 210
    · rw [hw,if_pos hsmall,residualExcess,if_pos hsmall]
      have hbig := (mesh_density_cutoff_large hz hlog (show 2048 ≤ i by omega)
        (j:=k+1) (by omega) (by have := hk.2; omega)).trans (mem_primeBin.mp hp).2.1
      have hp₀ : (0:ℝ) < p := by linarith
      have hlogp : 30000 ≤ Real.log (p:ℝ) := (Real.le_log_iff_exp_le hp₀).mpr
        ((Real.exp_le_exp.mpr (by norm_num : (30000:ℝ) ≤ 600000)).trans (by linarith))
      refine ⟨Pass153.high_seed_main hbig (by omega) (by omega), (strictSeed p _).upper.certificate.upper, ?_⟩
      exact (seed_norm_le hp₁ hlogp (by omega)).trans
        (le_mul_of_one_le_left (scheduleScale_nonneg hp₁ _) (by norm_num [C]))
    · rw [hw,if_neg hsmall,residualExcess,if_neg hsmall]
      have hmain := scheduled_upper_quarter_main Pass156.terminal_lower_at_sweep_height
        Pass156.refined_plan_certified quarter_plan_certified (by decide : 13 ≤ 13)
        hp₁ hready' (by omega) (by omega)
      have hnorm := scheduled_upper_norm plan_certified (by decide : 13 ≤ 13)
        hp₁ hready (by omega) (by omega)
      exact ⟨hmain.1,hmain.2,hnorm.trans (mul_le_mul_of_nonneg_right
        (scheduleBudget_le_thirteen (by decide)) (scheduleScale_nonneg hp₁ _))⟩
  have hlev₀ : (((b-32:ℕ):ℝ)/32) ≤ (((k-1024:ℕ):ℝ)/1024) := by
    have hnat : 32*(b-32) ≤ k-1024 := by dsimp [b]; omega
    have hreal : (32:ℝ)*(↑(b-32:ℕ):ℝ) ≤ ↑(k-1024:ℕ) := by exact_mod_cast hnat
    linarith only [hreal]
  have hlev := (Real.rpow_le_rpow_of_exponent_le hp₁.le hlev₀).trans
    (divided_level_above_grid hz (show 0 < i by omega) (show 1024 ≤ k from le_trans (by decide) hk.1) hp)
  refine ⟨cert.1.trans hcostR,cert.2.1,cert.2.2.trans ?_⟩
  calc
    _ ≤ (3*10^62)*(dividedLevel z i p*sieveV p/10^76) := by
      unfold scheduleScale
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hlev (sieveV_pos _).le) (by norm_num)) (by norm_num)
    _ ≤ _ := by
      have hnon : 0 ≤ dividedLevel z i p*sieveV p := by
        unfold dividedLevel
        exact mul_nonneg (div_nonneg (Real.rpow_nonneg (by linarith) _)
          (show (0:ℝ) ≤ p by positivity)) (sieveV_pos _).le
      linarith only [hnon]

theorem child_at {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {i k p : ℕ} (hi : 4402 ≤ i) (hk : 4402 ≤ k) (hku : k+1 ≤ 32768)
    (hp : p ∈ primeBin (meshCut z i (k+1)) (meshCut z i k)) :
    scaledMain D p (childWeights z i p) ≤ (upper (k-1024):ℝ)+debit k ∧
      SieveUpper (strictSievePrimes (p:ℝ)) (childWeights z i p) ∧
      fullNorm p (childWeights z i p) ≤ dividedLevel z i p*sieveV p/10^13 := by
  have hidx := fine_index_eq hz (show 0 < i by omega) (show 0 < k by omega) hp
  by_cases hg : Pass147.gapIndex k
  · have hge : ¬k < 6514 := not_lt_of_ge hg.1
    simpa only [childWeights,Pass147.initialUpper,hidx,Pass147.initialUpperAt,if_neg hge,if_pos hg.2]
      using residual_at hz hlog hi hg hp
  have h := Pass147.initial_upper_at hz hlog (show 3073 ≤ i by omega) (show 3073 ≤ k by omega)
    hku hp (residualWeights z i) (fun h => (hg h).elim)
  simp only [childWeights,Pass147.initialUpper,hidx,debit,if_neg hg,Nat.cast_zero,add_zero]
  refine ⟨h.1,h.2.1,h.2.2.trans ?_⟩
  have hp₀ : (0:ℝ) < p := by exact_mod_cast (mem_primeBin.mp hp).1.pos
  have hnon : 0 ≤ dividedLevel z i p*sieveV p := by
    unfold dividedLevel
    exact mul_nonneg (div_nonneg (Real.rpow_nonneg (by linarith) _) hp₀.le) (sieveV_pos _).le
  unfold Pass147.initialCostAt
  rw [if_neg hg]
  split <;> linarith only [hnon]

end
end TwinJacobsthal.Pass158

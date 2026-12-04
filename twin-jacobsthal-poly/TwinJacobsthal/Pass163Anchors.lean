import TwinJacobsthal.Pass163Schedule
import TwinJacobsthal.Pass157Main

namespace TwinJacobsthal.Pass163
open Pass126 Pass127 Pass128 Pass129 Pass133 Pass138 Pass139 Pass146 Pass153 Pass156 Pass160 Pass161
open Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 15000

abbrev Weight := Finset ℕ → ℚ

def rowScale (t : ℕ) (z : ℝ) : ℝ := z^((2*t:ℕ)/1024:ℝ)/10^76

def lowerAnchor (a : ℝ) : Weight :=
  if ha : 19 ≤ a then (terminalLower a ha).weights else fun _ => 0

def upperAnchor (a : ℝ) : Weight := (strictSeed a (Pass146.shortLevel a 688)).upper.weights

def seedWeight (t : ℕ) (a : ℝ) : Weight := (strictSeed a (fineSeedLevel a (2*t))).upper.weights

private theorem cutoff_from_log {z : ℝ} (hz : 1 < z) (hlog : 600001 ≤ Real.log z) :
    Real.exp 600000+1 ≤ z := by
  have h := (Real.le_log_iff_exp_le (show 0 < z by linarith)).mp hlog
  have hE : Real.exp (600001:ℝ) = Real.exp 600000*Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  rw [hE] at h
  have hb := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1:ℝ)) (Real.exp_pos 600000).le
  linarith only [h,hb,Real.one_le_exp (by norm_num : (0:ℝ) ≤ 600000)]

theorem row_scale_pos {z : ℝ} (hz : 1 < z) (t : ℕ) : 0 < rowScale t z :=
  div_pos (Real.rpow_pos_of_pos (by linarith) _) (by norm_num)

theorem scaled_cut {z : ℝ} (hz : 1 < z) (t : ℕ) {k : ℕ} (hk : 0 < k) :
    rowScale k (meshCut z (2*t) (2*k)) = rowScale t z := by
  unfold rowScale meshCut
  rw [← Real.rpow_mul (show 0 ≤ z by linarith)]
  congr 2
  have hK : (((2*k:ℕ):ℝ)) ≠ 0 := by exact_mod_cast (show 2*k ≠ 0 by omega)
  field_simp [hK]

theorem seed_row_valid {z : ℝ} (hz : 1 < z) {t : ℕ} (ht : 1025 ≤ t) (ht' : t < 15616)
    (hlog : ((seedRow t).height:ℝ) ≤ Real.log z) :
    SieveUpper (strictSievePrimes z) (seedWeight t z) ∧
      scaledMain D z (seedWeight t z)-(D:ℝ) ≤ (seedRow t).cost ∧
      fullNorm z (seedWeight t z) ≤ rowScale t z*sieveV z*(seedRow t).cost := by
  have hl : 2500000 ≤ Real.log z := hlog
  have h := fine_seed_certificate (cutoff_from_log hz (by linarith)) hl
    (j:=2*t) (by omega) (by omega)
  have h1 : (1:ℝ) ≤ (seedRow t).cost := by exact_mod_cast (le_max_left 1 (fineSeedExcess (2*t)))
  have hc : (fineSeedExcess (2*t):ℝ) ≤ (seedRow t).cost := by
    exact_mod_cast (le_max_right 1 (fineSeedExcess (2*t)))
  refine ⟨h.2.1,h.1.trans hc,h.2.2.trans ?_⟩
  calc
    _ = rowScale t z*sieveV z := by unfold rowScale; ring
    _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (row_scale_pos hz _).le (sieveV_pos z).le) h1

private theorem lower_anchor_self_norm {a : ℝ} (ha : 19 ≤ a) (hbig : Real.exp 30000+1 ≤ a) :
    fullNorm a (terminalLower a ha).weights ≤ rowScale 16128 a*sieveV a := by
  have ha1 : 1 < a := by linarith
  have heq : blockCut a 1008 1008 = a := by unfold blockCut meshCut; norm_num
  have h (b : ℝ) (hb : b = blockCut a 1008 1008) (h19 : 19 ≤ b) :
      fullNorm b (terminalLower b h19).weights ≤ scheduleScale a 1008 := by
    subst b
    exact lower_anchor_norm ha1 (by decide : 97 ≤ 1008) (by decide : 1008 ≤ 1008)
      (by simpa only [heq] using hbig) h19
  have hl := h a heq.symm ha
  refine hl.trans_eq ?_
  unfold scheduleScale rowScale
  norm_num
  ring

theorem lower_anchor_valid {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {t : ℕ} (ht : 2048 ≤ 2*t) :
    let a := meshCut z (2*t) 32256
    SieveLower (strictSievePrimes a) (lowerAnchor a) ∧
      (D:ℝ)-scaledMain D a (lowerAnchor a) ≤ 5061 ∧
      fullNorm a (lowerAnchor a) ≤ rowScale t z*sieveV a*5061 := by
  let a := meshCut z (2*t) 32256
  have hb : Real.exp 600000+1 ≤ a := mesh_density_cutoff_large hz hlog ht (by decide) (by decide)
  have hb' : Real.exp 30000+1 ≤ a :=
    (add_le_add_right (Real.exp_le_exp.mpr (by norm_num : (30000:ℝ) ≤ 600000)) 1).trans hb
  have ha : 19 ≤ a := by linarith only [hb',Real.add_one_le_exp (30000:ℝ)]
  have hl : 30000 ≤ Real.log a :=
    (Real.le_log_iff_exp_le (by linarith : 0 < a)).mpr (by linarith only [hb'])
  change SieveLower (strictSievePrimes a) (lowerAnchor a) ∧
    (D:ℝ)-scaledMain D a (lowerAnchor a) ≤ 5061 ∧ _
  rw [lowerAnchor, dif_pos ha]
  refine ⟨terminal_lower_sign ha, terminal_lower_at_sweep_height ha hl, (lower_anchor_self_norm ha hb').trans ?_⟩
  have he : rowScale 16128 a = rowScale t z := scaled_cut hz t (by decide)
  rw [he]
  exact le_mul_of_one_le_right (mul_nonneg (row_scale_pos hz _).le (sieveV_pos a).le) (by norm_num)

theorem upper_anchor_valid {z : ℝ} (hz : 1 < z) (hlog : 9600016 ≤ Real.log z)
    {t : ℕ} (ht : 2048 ≤ 2*t) :
    let a := meshCut z (2*t) 22016
    SieveUpper (strictSievePrimes a) (upperAnchor a) ∧
      scaledMain D a (upperAnchor a)-(D:ℝ) ≤ upperTerminalCost ∧
      fullNorm a (upperAnchor a) ≤ rowScale t z*sieveV a*upperTerminalCost := by
  let a := meshCut z (2*t) 22016
  have hb : Real.exp 600000+1 ≤ a := mesh_density_cutoff_large hz hlog ht (by decide) (by decide)
  have ha : 1 < a := by linarith [Real.exp_pos (600000:ℝ)]
  have hl : 30000 ≤ Real.log a :=
    (Real.le_log_iff_exp_le (by linarith : 0 < a)).mpr
      (by linarith only [hb,Real.exp_le_exp.mpr (by norm_num : (30000:ℝ) ≤ 600000)])
  have hm := high_seed_main hb (by decide : 65 ≤ 688) (by decide : 688 ≤ 975)
  have hR : upperTerminalCost = highSeedCost 688 := by rfl
  change SieveUpper (strictSievePrimes a) (upperAnchor a) ∧
    scaledMain D a (upperAnchor a)-(D:ℝ) ≤ upperTerminalCost ∧ _
  rcases high_anchor_budget_688 with ⟨hcost,_⟩
  have h1 : (1:ℝ) ≤ upperTerminalCost := by rw [hR,hcost]; norm_num
  refine ⟨(strictSeed a _).upper.certificate.upper,?_,?_⟩
  · rw [hR]
    unfold upperAnchor
    linarith only [hm]
  · refine (seed_norm_le ha hl (by decide : 32 ≤ 688)).trans ?_
    have he : rowScale 11008 a = rowScale t z := scaled_cut hz t (by decide)
    calc
      _ = rowScale 11008 a*sieveV a := by unfold scheduleScale rowScale; norm_num; ring
      _ = rowScale t z*sieveV a := by rw [he]
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (row_scale_pos hz _).le (sieveV_pos a).le) h1

end
end TwinJacobsthal.Pass163

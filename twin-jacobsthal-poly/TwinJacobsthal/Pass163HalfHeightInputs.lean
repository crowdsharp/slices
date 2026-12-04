import TwinJacobsthal.Pass163Anchors
import TwinJacobsthal.Pass163LocalWindow
import TwinJacobsthal.Pass141ShortBudget

namespace TwinJacobsthal.Pass163
open Pass126 Pass127 Pass128 Pass129 Pass133 Pass138 Pass139 Pass141 Pass146 Pass153 Pass156 Pass160 Pass161
open Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000

/-- The larger remainder allowance permits the seed height to be halved. -/
def halfScale (t : ℕ) (z : ℝ) : ℝ := z^((2*t:ℕ)/1024:ℝ)/10^18

theorem half_scale_pos {z : ℝ} (hz : 1 < z) (t : ℕ) : 0 < halfScale t z :=
  div_pos (Real.rpow_pos_of_pos (by linarith) _) (by norm_num)

theorem row_scale_le_half_scale {z : ℝ} (hz : 1 < z) (t : ℕ) : rowScale t z ≤ halfScale t z := by
  unfold rowScale halfScale
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg (by linarith) _) (by norm_num) (by norm_num)

private theorem half_scale_identity (t : ℕ) (z : ℝ) : halfScale t z = 10^58*rowScale t z := by
  unfold halfScale rowScale
  ring

theorem half_scale_cut {z : ℝ} (hz : 1 < z) (t : ℕ) {k : ℕ} (hk : 0 < k) :
    halfScale k (meshCut z (2*t) (2*k)) = halfScale t z := by
  simp only [half_scale_identity,scaled_cut hz t hk]

theorem half_seed_row_valid {z : ℝ} (hz : 1 < z) {t : ℕ} (ht : 1025 ≤ t) (ht' : t < 15616)
    (hlog : ((seedRow t).height:ℝ)/2 ≤ Real.log z) :
    SieveUpper (strictSievePrimes z) (seedWeight t z) ∧
      scaledMain D z (seedWeight t z)-(D:ℝ) ≤ (seedRow t).cost ∧
      fullNorm z (seedWeight t z) ≤ halfScale t z*sieveV z*(seedRow t).cost := by
  have hlog' : (1250000:ℝ) ≤ Real.log z := by
    norm_num [seedRow] at hlog
    exact hlog
  have hb := exp_cut_of_scaled_log hz (i:=1) (j:=1) (by decide) (by push_cast; linarith)
  have hbig : Real.exp 600000+1 ≤ z := by
    simpa [meshCut] using hb
  have hpos : (1:ℝ) ≤ (seedRow t).cost := by exact_mod_cast (le_max_left 1 (fineSeedExcess (2*t)))
  have hcost : (fineSeedExcess (2*t):ℝ) ≤ (seedRow t).cost := by
    exact_mod_cast (le_max_right 1 (fineSeedExcess (2*t)))
  have hn : fullNorm z (seedWeight t z) ≤ halfScale t z*sieveV z := by
    by_cases he : 2*t ≤ 5489
    · have hh := early_short_full_norm hz (by linarith : (1200000:ℝ) ≤ Real.log z) (j:=2*t) (by omega)
      simp only [seedWeight,fineSeedLevel,if_pos he]
      exact hh.trans_eq (by unfold halfScale; ring)
    · let b := 2*t/32
      have heq : fineSeedLevel z (2*t) = Pass146.shortLevel z b := by simp [fineSeedLevel,he,b]
      have hs := seed_norm_le hz (by linarith : (30000:ℝ) ≤ Real.log z) (i:=b) (by unfold b; omega)
      have hgrid : ((32:ℝ)*(b:ℝ)) ≤ ((2*t:ℕ):ℝ) := by exact_mod_cast (show 32*b ≤ 2*t by unfold b; omega)
      have hu := Real.rpow_le_rpow_of_exponent_le hz.le
        (show (b:ℝ)/32 ≤ ((2*t:ℕ):ℝ)/1024 by linarith only [hgrid])
      rw [seedWeight,heq]
      refine hs.trans ?_
      unfold scheduleScale halfScale
      calc
        _ ≤ z^((2*t:ℕ)/1024:ℝ)*sieveV z/10^76 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu (sieveV_pos z).le) (by norm_num)
        _ ≤ z^((2*t:ℕ)/1024:ℝ)*sieveV z/10^18 := by
          exact div_le_div_of_nonneg_left
            (mul_nonneg (Real.rpow_nonneg (by linarith) _) (sieveV_pos z).le) (by norm_num) (by norm_num)
        _ = _ := by ring
  refine ⟨(strictSeed z _).upper.certificate.upper,?_,hn.trans ?_⟩
  · apply le_trans _ hcost
    unfold seedWeight fineSeedLevel fineSeedExcess
    by_cases he : 2*t ≤ 5489
    · simpa only [if_pos he] using early_seed_excess_bound hbig (j:=2*t) (by omega) he
    · have hm := high_seed_main hbig (b:=2*t/32) (by omega) (by omega)
      simp only [if_neg he]
      linarith only [hm]
  · exact le_mul_of_one_le_right (mul_nonneg (half_scale_pos hz t).le (sieveV_pos z).le) hpos

private theorem lower_anchor_half_self {a : ℝ} (ha : 19 ≤ a) (hbig : Real.exp 30000+1 ≤ a) :
    fullNorm a (terminalLower a ha).weights ≤ halfScale 16128 a*sieveV a := by
  have ha1 : 1 < a := by linarith
  have heq : blockCut a 1008 1008 = a := by unfold blockCut meshCut; norm_num
  have h (b : ℝ) (hb : b = blockCut a 1008 1008) (h19 : 19 ≤ b) :
      fullNorm b (terminalLower b h19).weights ≤ scheduleScale a 1008 := by
    subst b
    exact lower_anchor_norm ha1 (by decide : 97 ≤ 1008) (by decide : 1008 ≤ 1008)
      (by simpa only [heq] using hbig) h19
  refine (h a heq.symm ha).trans ?_
  have he : scheduleScale a 1008 = rowScale 16128 a*sieveV a := by
    unfold scheduleScale rowScale
    norm_num
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_right (row_scale_le_half_scale ha1 _) (sieveV_pos a).le

theorem half_lower_anchor_valid {z : ℝ} (hz : 1 < z) {t : ℕ}
    (hlarge : Real.exp 600000+1 ≤ meshCut z (2*t) 32256) :
    let a := meshCut z (2*t) 32256
    SieveLower (strictSievePrimes a) (lowerAnchor a) ∧
      (D:ℝ)-scaledMain D a (lowerAnchor a) ≤ 5061 ∧
      fullNorm a (lowerAnchor a) ≤ halfScale t z*sieveV a*5061 := by
  let a := meshCut z (2*t) 32256
  have hb' : Real.exp 30000+1 ≤ a :=
    (add_le_add_right (Real.exp_le_exp.mpr (by norm_num : (30000:ℝ) ≤ 600000)) 1).trans hlarge
  have ha : 19 ≤ a := by linarith only [hb',Real.add_one_le_exp (30000:ℝ)]
  have hl : 30000 ≤ Real.log a :=
    (Real.le_log_iff_exp_le (by linarith : 0 < a)).mpr (by linarith only [hb'])
  change SieveLower (strictSievePrimes a) (lowerAnchor a) ∧
    (D:ℝ)-scaledMain D a (lowerAnchor a) ≤ 5061 ∧ _
  rw [lowerAnchor,dif_pos ha]
  refine ⟨terminal_lower_sign ha,terminal_lower_at_sweep_height ha hl,(lower_anchor_half_self ha hb').trans ?_⟩
  have he : halfScale 16128 a = halfScale t z := half_scale_cut hz t (by decide)
  rw [he]
  exact le_mul_of_one_le_right (mul_nonneg (half_scale_pos hz _).le (sieveV_pos a).le) (by norm_num)

theorem half_upper_anchor_valid {z : ℝ} (hz : 1 < z) {t : ℕ}
    (hlarge : Real.exp 600000+1 ≤ meshCut z (2*t) 22016) :
    let a := meshCut z (2*t) 22016
    SieveUpper (strictSievePrimes a) (upperAnchor a) ∧
      scaledMain D a (upperAnchor a)-(D:ℝ) ≤ upperTerminalCost ∧
      fullNorm a (upperAnchor a) ≤ halfScale t z*sieveV a*upperTerminalCost := by
  let a := meshCut z (2*t) 22016
  have ha : 1 < a := by linarith [Real.exp_pos (600000:ℝ)]
  have hl : 30000 ≤ Real.log a :=
    (Real.le_log_iff_exp_le (by linarith : 0 < a)).mpr
      (by linarith only [hlarge, Real.exp_le_exp.mpr (by norm_num : (30000:ℝ) ≤ 600000)])
  have hm := high_seed_main hlarge (by decide : 65 ≤ 688) (by decide : 688 ≤ 975)
  have hR : upperTerminalCost = highSeedCost 688 := by rfl
  change SieveUpper (strictSievePrimes a) (upperAnchor a) ∧
    scaledMain D a (upperAnchor a)-(D:ℝ) ≤ upperTerminalCost ∧ _
  rcases high_anchor_budget_688 with ⟨hcost,_⟩
  have h1 : (1:ℝ) ≤ upperTerminalCost := by rw [hR,hcost]; norm_num
  refine ⟨(strictSeed a _).upper.certificate.upper,?_,?_⟩
  · rw [hR]
    unfold upperAnchor
    linarith only [hm]
  · have he : halfScale 11008 a = halfScale t z := half_scale_cut hz t (by decide)
    refine (seed_norm_le ha hl (by decide : 32 ≤ 688)).trans ?_
    calc
      _ = rowScale 11008 a*sieveV a := by unfold scheduleScale rowScale; norm_num; ring
      _ ≤ halfScale 11008 a*sieveV a := mul_le_mul_of_nonneg_right (row_scale_le_half_scale ha _) (sieveV_pos a).le
      _ = halfScale t z*sieveV a := by rw [he]
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (half_scale_pos hz _).le (sieveV_pos a).le) h1

end
end TwinJacobsthal.Pass163

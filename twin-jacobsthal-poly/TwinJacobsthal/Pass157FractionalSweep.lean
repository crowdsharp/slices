import TwinJacobsthal.Pass157Main
import TwinJacobsthal.Pass157TightNorm
import TwinJacobsthal.Pass157ScheduleData
import TwinJacobsthal.Pass156TerminalLoss

namespace TwinJacobsthal.Pass157
open Pass126 Pass127 Pass128 Pass129 Pass133 Pass138 Pass139 Pass140 Pass146 Pass149 Pass150 Pass151 Pass152 Pass153 Pass156
open Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 21000

private theorem reference_at_least {z : ℝ} (hz : 1 < z) {j : ℕ} (hj : 32 ≤ j) :
    z ≤ rootReference z j := by
  have h₀ : 0 < 32*(j/32) := by omega
  have hle : 32*(j/32) ≤ j := by omega
  have h := meshCut_antitone hz.le j h₀ hle
  have hs : meshCut z j j = z := by
    unfold meshCut
    rw [div_self (by exact_mod_cast (show j ≠ 0 by omega)),Real.rpow_one]
  rwa [hs] at h

private theorem reference_cut {z : ℝ} (hz : 1 < z) {j : ℕ} (hj : 32 ≤ j) (a : ℕ) :
    blockCut (rootReference z j) (j/32) a = meshCut z j (32*a) := by
  unfold blockCut rootReference meshCut
  rw [← Real.rpow_mul (by linarith : 0 ≤ z)]
  congr 1
  push_cast
  have h : ((j/32:ℕ):ℝ) ≠ 0 := by exact_mod_cast (show j/32 ≠ 0 by omega)
  field_simp [h]

private theorem reference_scale_pow {z : ℝ} (hz : 1 < z) {j : ℕ} (hj : 32 ≤ j) :
    (rootReference z j)^(((j/32:ℕ):ℝ)/32) = z^((j:ℝ)/1024) := by
  unfold rootReference meshCut
  rw [← Real.rpow_mul (by linarith : 0 ≤ z)]
  congr 1
  push_cast
  have h : ((j/32:ℕ):ℝ) ≠ 0 := by exact_mod_cast (show j/32 ≠ 0 by omega)
  field_simp [h]
  ring

theorem reference_height_le {z : ℝ} (hz : 1 < z) {j R : ℕ}
    (hj : 32 ≤ j) (hlog : (roundUp (32*(j/32)*R) j:ℝ) ≤ Real.log z) :
    (R:ℝ) ≤ Real.log (rootReference z j) := by
  have hceil := le_roundUp_mul (32*(j/32)*R) (b:=j) (by omega)
  change 32*(j/32)*R ≤ roundUp (32*(j/32)*R) j*j at hceil
  have hR : ((32*(j/32):ℕ):ℝ)*(R:ℝ) ≤
      (roundUp (32*(j/32)*R) j:ℝ)*(j:ℝ) := by exact_mod_cast hceil
  have hb : (0:ℝ) < (32*(j/32):ℕ) := by exact_mod_cast (show 0 < 32*(j/32) by omega)
  unfold rootReference meshCut
  rw [Real.log_rpow (by linarith : 0 < z),div_mul_eq_mul_div]
  apply (le_div_iff₀ hb).mpr
  rw [mul_comm (R:ℝ)]
  exact hR.trans (by
    rw [mul_comm (roundUp (32*(j/32)*R) j:ℝ)]
    exact mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))

theorem tight_fractional_norm {z : ℝ} (hz : 1 < z) {j : ℕ}
    (hb₁ : 331 ≤ j/32) (hb₂ : j/32 ≤ 343)
    (hready : CandidateReady plan (rootReference z j) 12 (j/32)) :
    fullNorm z (fractionalUpper z j) ≤ z^((j:ℝ)/1024)*sieveV z/10^69 := by
  let b := j/32
  let x := rootReference z j
  let a := blockCut x b 688
  let U := scheduledUpper plan 12
  let W := lowerChild (lowerWith U) x b
  let A := sweepAnchor x b
  have hj : 32 ≤ j := by omega
  have hxz : z ≤ x := reference_at_least hz hj
  have hx : 1 < x := hz.trans_le hxz
  have ha : a = meshCut z j (32*688) := reference_cut hz hj 688
  have habig : Real.exp 30000+1 ≤ a :=
    candidate_block_high plan_certified hx (by decide : 12 < 13) (by omega) (by omega) hready
  have ha₅ : 5 ≤ a := by linarith [Real.add_one_le_exp (30000:ℝ)]
  have haz : a ≤ z := ha ▸ meshCut_le_parent hz.le (by omega) (by omega)
  have hax := haz.trans hxz
  have hsub : primeBin a z ⊆ primeBin a x := by
    intro p hp
    obtain ⟨h₁,h₂,h₃⟩ := mem_primeBin.mp hp
    exact mem_primeBin.mpr ⟨h₁,h₂,h₃.trans_le hxz⟩
  change fullNorm z (primeChain a z A W) ≤ _
  have hs : plan.Select 12 b (plan.upperData 12 b).1 := (quarter_norm_blocks hb₁ hb₂).1
  have hhr : Pass146.UpperReady plan x 13 b := by
    have h := upperData_succ (i:=b) plan_certified (by decide : 12 < 13)
    simpa only [Pass146.UpperReady,CandidateReady,h,if_pos hs] using hready
  have hnorm := scheduled_upper_tight_norm plan_certified weighted_plan13_certified
    (by decide : 13 ≤ 13) hx hhr (by omega) (by omega)
  rw [show (13:ℕ)=12+1 by decide, scheduledUpper_succ,if_pos hs] at hnorm
  change fullNorm x (primeChain a x A W) ≤ (weightedPlan13.bound 13 b:ℝ)*(scheduleScale x b/12) at hnorm
  have hp : fullNorm z (primeChain a z A W) ≤ fullNorm x (primeChain a x A W) := by
    rw [full_primeChain_norm ha₅ haz,full_primeChain_norm ha₅ hax]
    apply add_le_add_left
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p _ _
    apply mul_nonneg (by norm_num)
    unfold fullNorm
    exact_mod_cast sieveRemainder_nonneg (strictSievePrimes (p:ℝ)) (W p) (fun _ => 2) (by intros; norm_num)
  have hB : (weightedPlan13.bound 13 b:ℝ) ≤ 12*10^7 := by
    exact_mod_cast (quarter_norm_blocks hb₁ hb₂).2
  have hv : sieveV x ≤ sieveV z := sieveVPartialProduct_antitone (Nat.ceil_mono hxz)
  calc
    _ ≤ fullNorm x (primeChain a x A W) := hp
    _ ≤ (weightedPlan13.bound 13 b:ℝ)*(scheduleScale x b/12) := hnorm
    _ ≤ (12*10^7)*(scheduleScale x b/12) := mul_le_mul_of_nonneg_right hB
      (div_nonneg (scheduleScale_nonneg hx _) (by norm_num))
    _ ≤ _ := by
      unfold scheduleScale
      rw [reference_scale_pow hz hj]
      have h := mul_le_mul_of_nonneg_left hv
        (Real.rpow_nonneg (show 0 ≤ z by linarith) ((j:ℝ)/1024))
      linarith only [h]

theorem quarter_upper_certificate {z : ℝ} (hz : 1 < z) {j : ℕ} (hj : quarterGrid j)
    (hlog : (quarterHeight j:ℝ) ≤ Real.log z) :
    scaledMain D z (fractionalUpper z j) ≤ (D:ℝ)+quarterExcess j ∧
    SieveUpper (strictSievePrimes z) (fractionalUpper z j) ∧
    fullNorm z (fractionalUpper z j) ≤ z^((j:ℝ)/1024)*sieveV z/10^69 := by
  let b := j/32
  let x := rootReference z j
  let a := blockCut x b 688
  let U := scheduledUpper plan 12
  let W := lowerChild (lowerWith U) x b
  let A := sweepAnchor x b
  have hj' := hj
  unfold quarterGrid at hj'
  have hj₃ : 32 ≤ j := by omega
  have hb : 331 ≤ b ∧ b ≤ 343 := by dsimp [b]; omega
  have hxz : z ≤ x := reference_at_least hz hj₃
  have hx : 1 < x := hz.trans_le hxz
  have hreference : (quarterReferenceHeight b:ℝ) ≤ Real.log x :=
    reference_height_le (R:=quarterReferenceHeight b) hz hj₃ hlog
  have hcoarse : (referenceHeight b:ℝ) ≤ Real.log x := by
    apply le_trans _ hreference
    exact_mod_cast (le_max_left (referenceHeight b) (roundUp (688*600001) b))
  have hready : CandidateReady plan x 12 b :=
    ((Nat.cast_le (α:=ℝ)).mpr (le_max_right (refinedPlan.candidateHeight 12 b) _ )).trans hcoarse
  have hrefined : (refinedPlan.candidateHeight 12 b:ℝ) ≤ Real.log x :=
    ((Nat.cast_le (α:=ℝ)).mpr (le_max_left _ (plan.candidateHeight 12 b) )).trans hcoarse
  have hcut (d : ℕ) : blockCut x b d = meshCut z j (32*d) := reference_cut hz hj₃ d
  have ha : a = meshCut z j (32*688) := hcut 688
  have habig : Real.exp 30000+1 ≤ a :=
    candidate_block_high plan_certified hx (by decide : 12 < 13) (by omega) (by omega) hready
  have ha₅ : 5 ≤ a := by linarith [Real.add_one_le_exp (30000:ℝ)]
  have haz : a ≤ z := ha ▸ meshCut_le_parent hz.le (by omega) (by omega)
  have hceil : 688*600001 ≤ b*roundUp (688*600001) b := by
    rw [Nat.mul_comm b]
    exact le_roundUp_mul _ (by omega)
  have hceil' : (688:ℝ)*600001 ≤ (b:ℝ)*(roundUp (688*600001) b:ℝ) := by exact_mod_cast hceil
  have hh : (roundUp (688*600001) b:ℝ) ≤ Real.log x := by
    apply le_trans _ hreference
    exact_mod_cast (le_max_right (referenceHeight b) (roundUp (688*600001) b))
  have hlogA : Real.log a = Real.log x*((b:ℝ)/688) := by
    unfold a blockCut meshCut
    rw [Real.log_rpow (by linarith : 0 < x)]
    push_cast
    ring
  have htop : 600001 ≤ Real.log a := by
    rw [hlogA,←mul_div_assoc]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<688)).mpr
    rw [mul_comm (600001:ℝ),mul_comm (Real.log x)]
    exact hceil'.trans (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))
  have hAnchorHigh : Real.exp 600000+1 ≤ a := by
    have h := (Real.le_log_iff_exp_le (by linarith : 0 < a)).mp htop
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1:ℝ)) (Real.exp_pos 600000).le
    rw [←Real.exp_add,show (600000:ℝ)+1=600001 by norm_num] at he
    linarith [Real.one_le_exp (show (0:ℝ) ≤ 600000 by norm_num)]
  have hau : scaledMain D a A - (D:ℝ) ≤ highSeedCost 688 := by
    have h := high_seed_main hAnchorHigh (b:=688) (by decide) (by decide)
    change scaledMain D a A ≤ (D:ℝ)+highSeedCost 688 at h
    linarith only [h]
  have hc : ∀ d, b ≤ d → d < 688 →
      ∀ p ∈ primeBin (blockCut x b (d+1)) (blockCut x b d),
        (D:ℝ)-scaledMain D p (W p) ≤ quarterPlan.upperErrors Pass156.refinedPlan 12 d ∧
        SieveLower (strictSievePrimes (p:ℝ)) (W p) := by
    intro d hd hdt p hp
    have hidx := block_index_eq hx (show 0 < b by omega) (show 0 < d by omega) hp
    have hpr := terminal_upper_child_log hx refined_plan_certified (by decide : 12 < 13)
      (show 129 ≤ b by omega) hd hdt hp hrefined
    have hp₁ : (1:ℝ) < p := by exact_mod_cast (mem_primeBin.mp hp).1.one_lt
    have hl := quarter_lower_main terminal_lower_at_sweep_height refined_plan_certified quarter_plan_certified (by decide : 12 < 13)
      (fun hz hr hi ht => scheduled_upper_quarter_main terminal_lower_at_sweep_height refined_plan_certified quarter_plan_certified (by decide : 12 ≤ 13) hz hr hi ht)
      hp₁ hpr (by omega) (by omega)
    simpa only [W,U,lowerChild,hidx] using
      And.intro (sub_le_comm.mp hl.1) hl.2
  have hf : ∀ k < 688-b, ∀ p ∈ primeBin (meshCut z j (32*(b+k+1)))
      (meshCut z j (startTick j b k)),
      (D:ℝ)-scaledMain D p (W p) ≤ quarterPlan.upperErrors Pass156.refinedPlan 12 (b+k) := by
    intro k hk p hp
    have hu : meshCut z j (startTick j b k) ≤ blockCut x b (b+k) := by
      rw [hcut]
      by_cases h : k = 0
      · subst k
        apply meshCut_antitone hz.le _ (by omega)
        simp only [Nat.add_zero,startTick,if_pos rfl,if_true]
        dsimp [b]
        omega
      · rw [startTick,if_neg h]
    have hp' := mem_primeBin.mp hp
    have hb' : p ∈ primeBin (blockCut x b (b+k+1)) (blockCut x b (b+k)) := by
      rw [hcut]
      exact mem_primeBin.mpr ⟨hp'.1,hp'.2.1,hp'.2.2.trans_le hu⟩
    exact (hc (b+k) (by omega) (by omega) p hb').1
  have hcost := refined_fractional_chain_cost hz (show 0 < j by omega) hj₃
    (show j/32 < 688 by omega) (ha ▸ habig) (scaledMain D a A-D) (highSeedCost 688)
    (quarterPlan.upperErrors Pass156.refinedPlan 12) (fun p => (D:ℝ)-scaledMain D p (W p)) hau hf
  rw [←ha,←scaled_upper_chain ha₅ haz] at hcost
  let err := quarterPlan.upperErrors Pass156.refinedPlan 12
  let cell := quarterPlan.upperCell 12
  have hdiv := le_roundUp_mul (windowFractionCost (refinedErrors err) (4*688) (highSeedCost 688)
    (refinedCell err 688 cell) (4*j) ((4*j)/32)) (b:=(4*j)^2) (by positivity)
  change _ ≤ quarterExcess j*((4*j)^2) at hdiv
  rw [refined_fraction_eq (j:=j) (i:=129) (a:=688) (e:=highSeedCost 688)
    (err:=err) (cell:=cell) (by omega) (by omega)
    (quarter_plan_certified.upperEnd 12 (by decide))
    (fun k hk hkt => quarter_plan_certified.upperStep 12 (by decide) k hk hkt)] at hdiv
  have hr : (fractionCost (refinedErrors err) (4*j) ((4*j)/32) (4*688) (highSeedCost 688):ℝ) ≤
      (((4*j:ℕ):ℝ)^2)*quarterExcess j := by
    calc
      _ ≤ ((quarterExcess j*((4*j)^2):ℕ):ℝ) := (Nat.cast_le (α:=ℝ)).mpr hdiv
      _ = _ := by simp only [Nat.cast_mul,Nat.cast_pow,mul_comm (quarterExcess j:ℝ)]
  have hmain := le_of_mul_le_mul_left (hcost.trans hr) (by positivity : 0 < (((4*j:ℕ):ℝ)^2))
  have hsub : primeBin a z ⊆ primeBin a x := by
    intro p hp
    obtain ⟨h₁,h₂,h₃⟩ := mem_primeBin.mp hp
    exact mem_primeBin.mpr ⟨h₁,h₂,h₃.trans_le hxz⟩
  change scaledMain D z (primeChain a z A W) ≤ _ ∧
    SieveUpper (strictSievePrimes z) (primeChain a z A W) ∧
      fullNorm z (primeChain a z A W) ≤ _
  refine ⟨by linarith only [hmain], ?_, tight_fractional_norm hz hb.1 hb.2 hready⟩
  · apply primeChain_upper ha₅ haz
    · exact (strictSeed a (Pass146.shortLevel a 688)).upper.certificate.upper
    · intro p hp
      obtain ⟨d,hd,hdt,hp'⟩ := block_slab_bin hx (by omega : 0 < b) (by omega : b ≤ 688) (hsub hp)
      exact (hc d hd hdt p hp').2

end
end TwinJacobsthal.Pass157

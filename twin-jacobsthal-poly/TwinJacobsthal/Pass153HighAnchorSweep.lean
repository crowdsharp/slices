import TwinJacobsthal.Pass153HighAnchorData

namespace TwinJacobsthal.Pass153
open Pass126 Pass127 Pass128 Pass129 Pass133 Pass138 Pass139 Pass140 Pass146 Pass149 Pass150 Pass151 Pass152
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

private theorem reference_candidate_ready {z : ℝ} (hz : 1 < z) {j : ℕ}
    (hj : 32 ≤ j) (hlog : (fractionalHeight j:ℝ) ≤ Real.log z) :
    CandidateReady plan (rootReference z j) 12 (j/32) := by
  have hceil := le_roundUp_mul (32*(j/32)*plan.candidateHeight 12 (j/32)) (b:=j) (by omega)
  change 32*(j/32)*plan.candidateHeight 12 (j/32) ≤ fractionalHeight j*j at hceil
  have hR : ((32*(j/32):ℕ):ℝ)*(plan.candidateHeight 12 (j/32):ℝ) ≤
      (fractionalHeight j:ℝ)*(j:ℝ) := by exact_mod_cast hceil
  have hb : (0:ℝ) < (32*(j/32):ℕ) := by exact_mod_cast (show 0 < 32*(j/32) by omega)
  unfold CandidateReady rootReference meshCut
  rw [Real.log_rpow (by linarith : 0 < z)]
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hb).mpr
  rw [mul_comm (plan.candidateHeight 12 (j/32):ℝ)]
  exact hR.trans (by
    rw [mul_comm (fractionalHeight j:ℝ)]
    exact mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))

variable {S : SweepSchedule} {C : WeightedSchedule} {depth : ℕ}

private theorem lower_bounds (H : S.Certified depth) (HC : C.Certified S depth) {n : ℕ} (hn : n < depth)
    (hU : ∀ {z : ℝ} {i : ℕ}, 1 < z → Pass146.UpperReady S z n i → 65 ≤ i → i ≤ 975 →
      scaledMain D z (scheduledUpper S n z i) ≤ (D:ℝ)+C.bound n i ∧
        SieveUpper (strictSievePrimes z) (scheduledUpper S n z i))
    {z : ℝ} {i : ℕ} (hz : 1 < z) (hlog : Pass146.LowerReady S z n i)
    (hi : 97 ≤ i) (ht : i ≤ 1008) :
    (D:ℝ)-C.lowerBound n i ≤ scaledMain D z (lowerWith (scheduledUpper S n) z i) ∧
      SieveLower (strictSievePrimes z) (lowerWith (scheduledUpper S n) z i) := by
  let a := blockCut z i 1008
  have hlarge : Real.exp 30000+1 ≤ a := lower_block_high H hz hn hi ht hlog
  have ha : 19 ≤ a := by linarith [Real.add_one_le_exp (30000:ℝ)]
  have haz : a ≤ z := blockCut_le_root hz.le (by omega) ht
  let anchor := (terminalLower a ha).weights
  have he : lowerWith (scheduledUpper S n) z i=primeChain a z anchor (lowerChild (scheduledUpper S n) z i) := by
    simp only [lowerWith,a,anchor,dif_pos ha]
  have hnorm := terminal_lower_normalized ha
  have hanchor : (D:ℝ)-scaledMain D a anchor ≤ 80000 := by
    unfold scaledMain
    change (D:ℝ)-(D:ℝ)*((sieveMain (strictSievePrimes a) (terminalLower a ha).weights
      (fun p=>2/(p:ℚ)):ℝ)/sieveV a) ≤ _
    rw [terminal_lower_main_exact]
    norm_num [D] at hnorm ⊢
    linarith only [hnorm]
  have hc : ∀ b, i ≤ b → b < 1008 → ∀ p ∈ primeBin (blockCut z i (b+1)) (blockCut z i b),
      scaledMain D p (lowerChild (scheduledUpper S n) z i p) ≤ (D:ℝ)+C.bound n (b-32) ∧
        SieveUpper (strictSievePrimes (p:ℝ)) (lowerChild (scheduledUpper S n) z i p) := by
    intro b hb hbt p hp
    have hidx := block_index_eq hz (show 0 < i by omega) (show 0 < b by omega) hp
    have hp₁ : (1:ℝ) < p := by exact_mod_cast (mem_primeBin.mp hp).1.one_lt
    have hready := lower_height_branch hz H hn hi hb hbt hp hlog
    simpa only [lowerChild,hidx] using hU hp₁ hready (by omega) (by omega)
  have hcost := abel_block_chain_cost hz (show 0 < i by omega) ht hlarge
    ((D:ℝ)-scaledMain D a anchor) 80000 (fun b => C.bound n (b-32))
    (fun p => scaledMain D p (lowerChild (scheduledUpper S n) z i p)-D) hanchor
    (fun k hk p hp => by
      exact sub_le_iff_le_add.mpr (by
        simpa only [add_comm] using (hc (i+k) (by omega) (by omega) p hp).1))
  rw [← scaled_lower_chain (by linarith : 5 ≤ a) haz] at hcost
  have hrow := (Nat.cast_le (α:=ℝ)).mpr (weighted_lower_cost HC hn hi ht)
  push_cast only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hrow hcost
  have hbd := hcost.trans hrow
  rw [mul_comm (C.lowerBound n i:ℝ)] at hbd
  have hmain := le_of_mul_le_mul_left hbd (by positivity : 0 < ((32:ℝ)*i)^2)
  rw [he]
  refine ⟨by linarith only [hmain],?_⟩
  apply primeChain_lower (by linarith : 5 ≤ a) haz _ _ (terminal_lower_sign ha)
  intro p hp
  obtain ⟨b,hb,hbt,hbp⟩ := block_slab_bin hz (by omega) ht hp
  exact (hc b hb hbt p hbp).2

theorem high_anchor_upper_certificate {z : ℝ} (hz : 1 < z) {j : ℕ} (hj : highAnchorGrid j)
    (hlog : (fractionalHeight j:ℝ) ≤ Real.log z) :
    scaledMain D z (fractionalUpper z j) ≤ (D:ℝ)+highAnchorExcess j ∧
    SieveUpper (strictSievePrimes z) (fractionalUpper z j) ∧
    fullNorm z (fractionalUpper z j) ≤ z^((j:ℝ)/1024)*sieveV z/10^69 := by
  let b := j/32
  let x := rootReference z j
  let a := blockCut x b 688
  let U := scheduledUpper plan 12
  let W := lowerChild (lowerWith U) x b
  let A := sweepAnchor x b
  have hj' := hj
  unfold highAnchorGrid at hj'
  have hj₃ : 32 ≤ j := by omega
  have hb : 343 ≤ b ∧ b ≤ 345 := by dsimp [b]; omega
  have hbexact : b = 343 := by dsimp [b]; omega
  have hxz : z ≤ x := reference_at_least hz hj₃
  have hx : 1 < x := hz.trans_le hxz
  have hready : CandidateReady plan x 12 b := reference_candidate_ready hz hj₃ hlog
  have hcut (d : ℕ) : blockCut x b d = meshCut z j (32*d) := reference_cut hz hj₃ d
  have ha : a = meshCut z j (32*688) := hcut 688
  have habig : Real.exp 30000+1 ≤ a :=
    candidate_block_high plan_certified hx (by decide : 12 < 13) (by omega) (by omega) hready
  have ha₅ : 5 ≤ a := by linarith [Real.add_one_le_exp (30000:ℝ)]
  have haz : a ≤ z := ha ▸ meshCut_le_parent hz.le (by omega) (by omega)
  have hax := haz.trans hxz
  have hanchorReq : 600001*688 ≤ b*plan.candidateHeight 12 b := by
    simpa only [hbexact] using anchor_block_343.1
  have hanchorReq' : (600001:ℝ)*688 ≤ (b:ℝ)*(plan.candidateHeight 12 b:ℝ) := by
    exact_mod_cast hanchorReq
  have hanchorHeight : 600001 ≤ Real.log a := by
    have hx0 : 0 < x := by linarith
    have hloga : Real.log a = (b:ℝ)*Real.log x/688 := by
      unfold a blockCut meshCut
      rw [Real.log_rpow hx0]
      push_cast
      ring
    rw [hloga]
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 688)).mpr
    exact hanchorReq'.trans (mul_le_mul_of_nonneg_left hready (Nat.cast_nonneg _))
  have hanchorBig : Real.exp 600000+1 ≤ a := by
    have h₀ : Real.exp 600001 ≤ a := (Real.le_log_iff_exp_le (by linarith)).mp hanchorHeight
    have he : Real.exp 600000 * Real.exp 1 = Real.exp 600001 := by rw [← Real.exp_add]; norm_num
    have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos 600000).le
    rw [he] at h₁
    linarith [Real.one_le_exp (show (0:ℝ) ≤ 600000 by norm_num)]
  have hau : scaledMain D a A - (D:ℝ) ≤ highSeedCost 688 := by
    have h := high_seed_main (z:=a) (b:=688) hanchorBig (by decide) (by decide)
    exact sub_le_iff_le_add.mpr (by simpa only [add_comm] using h)
  have hc : ∀ d, b ≤ d → d < 688 →
      ∀ p ∈ primeBin (blockCut x b (d+1)) (blockCut x b d),
        (D:ℝ)-scaledMain D p (W p) ≤ weightedPlan13.lowerBound 12 (d-32) ∧
        SieveLower (strictSievePrimes (p:ℝ)) (W p) := by
    intro d hd hdt p hp
    have hidx := block_index_eq hx (show 0 < b by omega) (show 0 < d by omega) hp
    have hpr := candidate_height_branch hx plan_certified (by decide : 12 < 13)
      (show 129 ≤ b by omega) hd hdt hp hready
    have hp₁ : (1:ℝ) < p := by exact_mod_cast (mem_primeBin.mp hp).1.one_lt
    have hl := lower_bounds plan_certified weighted_plan13_certified (by decide : 12 < 13)
      (fun hz hr hi ht => scheduled_upper_weighted_main_sign plan_certified
        weighted_plan13_certified (by decide : 12 ≤ 13) hz hr hi ht)
      hp₁ hpr (by omega) (by omega)
    simpa only [W,U,lowerChild,hidx] using
      And.intro (sub_le_comm.mp hl.1) hl.2
  have hf : ∀ k < 688-b, ∀ p ∈ primeBin (meshCut z j (32*(b+k+1)))
      (meshCut z j (startTick j b k)),
      (D:ℝ)-scaledMain D p (W p) ≤ weightedPlan13.lowerBound 12 (b+k-32) := by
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
  have hcost := fractional_chain_cost hz (show 0 < j by omega)
    (show j < 32*(b+1) by dsimp [b]; omega) (show b < 688 by omega)
    (ha ▸ habig) (scaledMain D a A-D) (highSeedCost 688)
      (fun d => weightedPlan13.lowerBound 12 (d-32)) (fun p => (D:ℝ)-scaledMain D p (W p)) hau hf
  rw [←ha,←scaled_upper_chain ha₅ haz] at hcost
  have hdiv := le_roundUp_mul (fractionCost (fun d => weightedPlan13.lowerBound 12 (d-32))
    j b 688 (highSeedCost 688)) (b:=j^2) (by positivity)
  change _ ≤ highAnchorExcess j*(j^2) at hdiv
  have hr : (fractionCost (fun d => weightedPlan13.lowerBound 12 (d-32))
      j b 688 (highSeedCost 688):ℝ) ≤ (j:ℝ)^2*highAnchorExcess j := by
    rw [mul_comm]
    exact_mod_cast hdiv
  have hmain := le_of_mul_le_mul_left (hcost.trans hr) (by positivity : 0 < (j:ℝ)^2)
  have hsub : primeBin a z ⊆ primeBin a x := by
    intro p hp
    obtain ⟨h₁,h₂,h₃⟩ := mem_primeBin.mp hp
    exact mem_primeBin.mpr ⟨h₁,h₂,h₃.trans_le hxz⟩
  change scaledMain D z (primeChain a z A W) ≤ _ ∧
    SieveUpper (strictSievePrimes z) (primeChain a z A W) ∧
      fullNorm z (primeChain a z A W) ≤ _
  refine ⟨by linarith only [hmain], ?_, ?_⟩
  · apply primeChain_upper ha₅ haz
    · exact (strictSeed a (Pass146.shortLevel a 688)).upper.certificate.upper
    · intro p hp
      obtain ⟨d,hd,hdt,hp'⟩ := block_slab_bin hx (by omega : 0 < b) (by omega : b ≤ 688) (hsub hp)
      exact (hc d hd hdt p hp').2
  · have hs : plan.Select 12 b (plan.upperData 12 b).1 := by
      simpa only [hbexact] using anchor_block_343.2.1
    have hhr : Pass146.UpperReady plan x 13 b := by
      have h := upperData_succ (i:=b) plan_certified (by decide : 12 < 13)
      simpa only [Pass146.UpperReady,CandidateReady,h,if_pos hs] using hready
    have hnorm := scheduled_upper_weighted_norm plan_certified weighted_plan13_certified
      (by decide : 13 ≤ 13) hx hhr (by omega) (by omega)
    rw [show (13:ℕ)=12+1 by decide, scheduledUpper_succ,if_pos hs] at hnorm
    change fullNorm x (primeChain a x A W) ≤ (weightedPlan13.bound 13 b:ℝ)*scheduleScale x b at hnorm
    have hp : fullNorm z (primeChain a z A W) ≤ fullNorm x (primeChain a x A W) := by
      rw [full_primeChain_norm ha₅ haz,full_primeChain_norm ha₅ hax]
      apply add_le_add_left
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro p _ _
      apply mul_nonneg (by norm_num)
      unfold fullNorm
      exact_mod_cast sieveRemainder_nonneg (strictSievePrimes (p:ℝ)) (W p) (fun _ => 2) (by intros; norm_num)
    have hB : (weightedPlan13.bound 13 b:ℝ) ≤ 10^7 := by
      rw [hbexact]
      exact_mod_cast anchor_block_343.2.2
    have hv : sieveV x ≤ sieveV z := sieveVPartialProduct_antitone (Nat.ceil_mono hxz)
    calc
      _ ≤ fullNorm x (primeChain a x A W) := hp
      _ ≤ (weightedPlan13.bound 13 b:ℝ)*scheduleScale x b := hnorm
      _ ≤ 10^7*scheduleScale x b := mul_le_mul_of_nonneg_right hB (scheduleScale_nonneg hx _)
      _ ≤ _ := by
        unfold scheduleScale
        rw [reference_scale_pow hz hj₃]
        have h := mul_le_mul_of_nonneg_left hv
          (Real.rpow_nonneg (show 0 ≤ z by linarith) ((j:ℝ)/1024))
        linarith only [h]

end
end TwinJacobsthal.Pass153

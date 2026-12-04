import TwinJacobsthal.Pass140Sweeps
import TwinJacobsthal.Pass142Seed
import TwinJacobsthal.Pass142HeightTransfer

namespace TwinJacobsthal.Pass142
open Pass126 Pass127 Pass128 Pass129 Pass133 Pass138 Pass139 Pass140 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 1500000

/-- Select the certified numerical envelope at every block, using the old
weights if the next pair of sweeps does not improve that envelope. -/
def extendedUpper (n : ℕ) : ℝ → ℕ → Finset ℕ → ℚ :=
  Nat.rec (fun z i => (strictSeed z (shortLevel z i)).upper.weights)
    (fun k prior z i =>
      if 321 ≤ i ∧ i ≤ 688 ∧ candidateExcess k i ≤ iterExcess k i then
        upperCandidate prior z i
      else prior z i) n

theorem extendedUpper_succ (n : ℕ) (z : ℝ) (i : ℕ) :
    extendedUpper (n+1) z i =
      if 321 ≤ i ∧ i ≤ 688 ∧ candidateExcess n i ≤ iterExcess n i then
        upperCandidate (extendedUpper n) z i
      else extendedUpper n z i := rfl

private theorem lower_main_sign {n : ℕ} (hn : n < 4)
    (hU : ∀ {z : ℝ} {i : ℕ}, 1 < z → UpperHeightReady z i n → 257 ≤ i → i ≤ 975 →
      scaledMain D z (extendedUpper n z i) ≤ (D:ℝ)+iterExcess n i ∧
        SieveUpper (strictSievePrimes z) (extendedUpper n z i))
    {z : ℝ} {i : ℕ} (hz : 1 < z) (hlog : LowerHeightReady z i n)
    (hi : 289 ≤ i) (ht : i ≤ 1008) :
    (D:ℝ)-lowerDeficit n i ≤ scaledMain D z (lowerWith (extendedUpper n) z i) ∧
      SieveLower (strictSievePrimes z) (lowerWith (extendedUpper n) z i) := by
  let a := blockCut z i 1008
  have hlarge : Real.exp 600000+1 ≤ a := lower_block_high hz hn hi ht hlog
  have ha : 19 ≤ a := by linarith [Real.add_one_le_exp (600000:ℝ)]
  have haz : a ≤ z := blockCut_le_root hz.le (by omega) ht
  let anchor := (terminalLower a ha).weights
  have he : lowerWith (extendedUpper n) z i=primeChain a z anchor (lowerChild (extendedUpper n) z i) := by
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
      scaledMain D p (lowerChild (extendedUpper n) z i p) ≤ (D:ℝ)+iterExcess n (b-32) ∧
        SieveUpper (strictSievePrimes (p:ℝ)) (lowerChild (extendedUpper n) z i p) := by
    intro b hb hbt p hp
    have hidx := block_index_eq hz (show 0 < i by omega) (show 0 < b by omega) hp
    have hp₁ : (1:ℝ) < p := by exact_mod_cast (mem_primeBin.mp hp).1.one_lt
    have hready := lower_height_branch hz hn hi hb hbt hp hlog
    simpa only [lowerChild,hidx] using hU hp₁ hready (by omega) (by omega)
  have hcost := block_chain_cost hz (show 0 < i by omega) ht hlarge
    ((D:ℝ)-scaledMain D a anchor) 80000 (fun b => iterExcess n (b-32))
    (fun p => scaledMain D p (lowerChild (extendedUpper n) z i p)-D) hanchor
    (fun k hk p hp => by
      exact sub_le_iff_le_add.mpr (by
        simpa only [add_comm] using (hc (i+k) (by omega) (by omega) p hp).1))
  rw [← scaled_lower_chain (by linarith : 5 ≤ a) haz] at hcost
  have hrow := (Nat.cast_le (α:=ℝ)).mpr (lower_deficit_bound hn hi ht)
  push_cast only [Nat.cast_add,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hrow hcost
  have hbd := hcost.trans hrow
  rw [mul_comm (lowerDeficit n i:ℝ)] at hbd
  have hmain := le_of_mul_le_mul_left hbd (by positivity : 0 < ((32:ℝ)*i)^2)
  rw [he]
  refine ⟨by linarith only [hmain],?_⟩
  apply primeChain_lower (by linarith : 5 ≤ a) haz _ _ (terminal_lower_sign ha)
  intro p hp
  obtain ⟨b,hb,hbt,hbp⟩ := block_slab_bin hz (by omega) ht hp
  exact (hc b hb hbt p hbp).2

private theorem candidate_main_sign {n : ℕ} (hn : n < 4)
    (hL : ∀ {z : ℝ} {i : ℕ}, 1 < z → LowerHeightReady z i n → 289 ≤ i → i ≤ 1008 →
      (D:ℝ)-lowerDeficit n i ≤ scaledMain D z (lowerWith (extendedUpper n) z i) ∧
        SieveLower (strictSievePrimes z) (lowerWith (extendedUpper n) z i))
    {z : ℝ} {i : ℕ} (hz : 1 < z) (hlog : CandidateHeightReady z i n)
    (hi : 321 ≤ i) (ht : i ≤ 688) :
    scaledMain D z (upperCandidate (extendedUpper n) z i) ≤ (D:ℝ)+candidateExcess n i ∧
      SieveUpper (strictSievePrimes z) (upperCandidate (extendedUpper n) z i) := by
  let a := blockCut z i 688
  have hbig : Real.exp 600000+1 ≤ a := candidate_block_high hz hn hi ht hlog
  have ha₆ : Real.exp 6000 ≤ a := by
    linarith [Real.exp_le_exp.mpr (by norm_num : (6000:ℝ) ≤ 600000)]
  have ha : 5 ≤ a := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have haz : a ≤ z := blockCut_le_root hz.le (by omega) ht
  have hanchor : scaledMain D a (upperSweepAnchor z i)-(D:ℝ) ≤ seedExcess 688 := by
    have h := short_seed_main ha₆ (b:=688) (by decide) (by decide)
    exact sub_le_iff_le_add.mpr (by simpa only [add_comm] using h)
  let C := lowerChild (lowerWith (extendedUpper n)) z i
  have hc : ∀ b, i ≤ b → b < 688 → ∀ p ∈ primeBin (blockCut z i (b+1)) (blockCut z i b),
      (D:ℝ)-lowerDeficit n (b-32) ≤ scaledMain D p (C p) ∧
        SieveLower (strictSievePrimes (p:ℝ)) (C p) := by
    intro b hb hbt p hp
    have hidx := block_index_eq hz (show 0 < i by omega) (show 0 < b by omega) hp
    have hp₁ : (1:ℝ) < p := by exact_mod_cast (mem_primeBin.mp hp).1.one_lt
    have hready := candidate_height_branch hz hn hi hb hbt hp hlog
    simpa only [C,lowerChild,hidx] using hL hp₁ hready (by omega) (by omega)
  have hcost := block_chain_cost hz (show 0 < i by omega) ht hbig
    (scaledMain D a (upperSweepAnchor z i)-(D:ℝ)) (seedExcess 688) (fun b => lowerDeficit n (b-32))
    (fun p => (D:ℝ)-scaledMain D p (C p)) hanchor
    (fun k hk p hp => by
      exact sub_le_comm.mp (hc (i+k) (by omega) (by omega) p hp).1)
  rw [← scaled_upper_chain ha haz] at hcost
  have hrow := (Nat.cast_le (α:=ℝ)).mpr (upper_excess_bound hn hi ht)
  push_cast only [Nat.cast_add,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hrow hcost
  have hbd := hcost.trans hrow
  rw [mul_comm (candidateExcess n i:ℝ)] at hbd
  have hmain := le_of_mul_le_mul_left hbd (by positivity : 0 < ((32:ℝ)*i)^2)
  change scaledMain D z (primeChain a z (upperSweepAnchor z i) C) ≤ _ ∧
    SieveUpper (strictSievePrimes z) (primeChain a z (upperSweepAnchor z i) C)
  refine ⟨by linarith only [hmain],?_⟩
  apply primeChain_upper ha haz
  · exact (strictSeed a (shortLevel a 688)).upper.certificate.upper
  · intro p hp
    obtain ⟨b,hb,hbt,hbp⟩ := block_slab_bin hz (by omega) ht hp
    exact (hc b hb hbt p hbp).2

theorem extended_upper_main_sign {n : ℕ} (hn : n ≤ 4) {z : ℝ} {i : ℕ} (hz : 1 < z)
    (hlog : UpperHeightReady z i n) (hi : 257 ≤ i) (ht : i ≤ 975) :
    scaledMain D z (extendedUpper n z i) ≤ (D:ℝ)+iterExcess n i ∧
      SieveUpper (strictSievePrimes z) (extendedUpper n z i) := by
  induction n generalizing z i with
  | zero =>
    have hl : 600001 ≤ Real.log z := hlog
    have he := (Real.le_log_iff_exp_le (by linarith : 0 < z)).mp (show 6000 ≤ Real.log z by linarith)
    exact ⟨short_seed_main_low he hi ht,(strictSeed z (shortLevel z i)).upper.certificate.upper⟩
  | succ n ih =>
    by_cases hb : 321 ≤ i ∧ i ≤ 688
    · by_cases hc : candidateExcess n i ≤ iterExcess n i
      · have hs : 321 ≤ i ∧ i ≤ 688 ∧ candidateExcess n i ≤ iterExcess n i := ⟨hb.1,hb.2,hc⟩
        rw [extendedUpper_succ,if_pos hs,iterExcess_succ,if_pos hb,min_eq_left hc]
        have hn' : n < 4 := by omega
        exact candidate_main_sign hn'
          (lower_main_sign hn' (fun hz hr hi ht => ih hn'.le hz hr hi ht))
          hz (selected_height_ready hs hlog) hb.1 hb.2
      · have hneg : ¬ (321 ≤ i ∧ i ≤ 688 ∧ candidateExcess n i ≤ iterExcess n i) := by tauto
        rw [extendedUpper_succ,if_neg hneg,iterExcess_succ,if_pos hb,min_eq_right (le_of_not_ge hc)]
        exact ih (by omega) hz (carried_height_ready hneg hlog) hi ht
    · have hneg : ¬ (321 ≤ i ∧ i ≤ 688 ∧ candidateExcess n i ≤ iterExcess n i) := by tauto
      rw [extendedUpper_succ,if_neg hneg,iterExcess_succ,if_neg hb]
      exact ih (by omega) hz (carried_height_ready hneg hlog) hi ht

theorem sweeps_grid_2 {z : ℝ} {j : ℕ} (hz : 1 < z) (hlog : UpperHeightReady z (j/32) 2)
    (hj : 16672 ≤ j) (ht : j < 16768) :
    scaledMain D z (extendedUpper 2 z (j/32)) ≤ upper j ∧
      SieveUpper (strictSievePrimes z) (extendedUpper 2 z (j/32)) := by
  have h := extended_upper_main_sign (n:=2) (by decide) hz hlog (by omega) (by omega)
  have hr := (Nat.cast_le (α:=ℝ)).mpr (grid_row_2 hj ht)
  exact ⟨h.1.trans (by simpa only [Nat.cast_add] using hr),h.2⟩

theorem sweeps_grid_3 {z : ℝ} {j : ℕ} (hz : 1 < z) (hlog : UpperHeightReady z (j/32) 3)
    (hj : 15072 ≤ j) (ht : j < 16544) :
    scaledMain D z (extendedUpper 3 z (j/32)) ≤ upper j ∧
      SieveUpper (strictSievePrimes z) (extendedUpper 3 z (j/32)) := by
  have h := extended_upper_main_sign (n:=3) (by decide) hz hlog (by omega) (by omega)
  have hr := (Nat.cast_le (α:=ℝ)).mpr (grid_row_3 hj ht)
  exact ⟨h.1.trans (by simpa only [Nat.cast_add] using hr),h.2⟩

theorem sweeps_grid_4 {z : ℝ} {j : ℕ} (hz : 1 < z) (hlog : UpperHeightReady z (j/32) 4)
    (hj : 13952 ≤ j) (ht : j < 15072) :
    scaledMain D z (extendedUpper 4 z (j/32)) ≤ upper j ∧
      SieveUpper (strictSievePrimes z) (extendedUpper 4 z (j/32)) := by
  have h := extended_upper_main_sign (n:=4) (by decide) hz hlog (by omega) (by omega)
  have hr := (Nat.cast_le (α:=ℝ)).mpr (grid_row_4 hj ht)
  exact ⟨h.1.trans (by simpa only [Nat.cast_add] using hr),h.2⟩

end
end TwinJacobsthal.Pass142

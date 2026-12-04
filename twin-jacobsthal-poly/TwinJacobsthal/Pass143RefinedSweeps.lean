import TwinJacobsthal.Pass143SweepData
import TwinJacobsthal.Pass142Sweeps

namespace TwinJacobsthal.Pass143
open Pass126 Pass127 Pass128 Pass129 Pass133 Pass138 Pass139 Pass140 Pass142 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 1600000

private theorem refined_lower_main {n : ℕ} (hn : n < 4)
    (hU : ∀ {z : ℝ} {i : ℕ}, 1 < z → UpperHeightReady z i n → 257 ≤ i → i ≤ 975 →
      scaledMain D z (extendedUpper n z i) ≤ (D:ℝ)+refinedIterExcess n i)
    {z : ℝ} {i : ℕ} (hz : 1 < z) (hlog : LowerHeightReady z i n)
    (hi : 289 ≤ i) (ht : i ≤ 1008) :
    (D:ℝ)-refinedLowerDeficit n i ≤ scaledMain D z (lowerWith (extendedUpper n) z i) := by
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
      scaledMain D p (lowerChild (extendedUpper n) z i p) ≤ (D:ℝ)+refinedIterExcess n (b-32) := by
    intro b hb hbt p hp
    have hidx := block_index_eq hz (show 0 < i by omega) (show 0 < b by omega) hp
    have hp₁ : (1:ℝ) < p := by exact_mod_cast (mem_primeBin.mp hp).1.one_lt
    have hready := lower_height_branch hz hn hi hb hbt hp hlog
    simpa only [lowerChild,hidx] using hU hp₁ hready (by omega) (by omega)
  have hcost := block_chain_cost hz (show 0 < i by omega) ht hlarge
    ((D:ℝ)-scaledMain D a anchor) 80000 (fun b => refinedIterExcess n (b-32))
    (fun p => scaledMain D p (lowerChild (extendedUpper n) z i p)-D) hanchor
    (fun k hk p hp => by
      exact sub_le_iff_le_add.mpr (by
        simpa only [add_comm] using hc (i+k) (by omega) (by omega) p hp))
  rw [← scaled_lower_chain (by linarith : 5 ≤ a) haz] at hcost
  have hrow := (Nat.cast_le (α:=ℝ)).mpr (refined_lower_deficit_bound hn hi ht)
  push_cast only [Nat.cast_add,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hrow hcost
  have hbd := hcost.trans hrow
  rw [mul_comm (refinedLowerDeficit n i:ℝ)] at hbd
  have hmain := le_of_mul_le_mul_left hbd (by positivity : 0 < ((32:ℝ)*i)^2)
  rw [he]
  linarith only [hmain]

private theorem refined_candidate_main {n : ℕ} (hn : n < 4)
    (hL : ∀ {z : ℝ} {i : ℕ}, 1 < z → LowerHeightReady z i n → 289 ≤ i → i ≤ 1008 →
      (D:ℝ)-refinedLowerDeficit n i ≤ scaledMain D z (lowerWith (extendedUpper n) z i))
    {z : ℝ} {i : ℕ} (hz : 1 < z) (hlog : CandidateHeightReady z i n)
    (hi : 321 ≤ i) (ht : i ≤ 688) :
    scaledMain D z (upperCandidate (extendedUpper n) z i) ≤ (D:ℝ)+refinedCandidateExcess n i := by
  let a := blockCut z i 688
  have hbig : Real.exp 600000+1 ≤ a := candidate_block_high hz hn hi ht hlog
  have ha : 5 ≤ a := by linarith [Real.add_one_le_exp (600000:ℝ)]
  have haz : a ≤ z := blockCut_le_root hz.le (by omega) ht
  have hanchor : scaledMain D a (upperSweepAnchor z i)-(D:ℝ) ≤ highSeedExcess 688 := by
    have h := high_short_seed_main hbig (b:=688) (by decide) (by decide)
    exact sub_le_iff_le_add.mpr (by simpa only [add_comm] using h)
  let C := lowerChild (lowerWith (extendedUpper n)) z i
  have hc : ∀ b, i ≤ b → b < 688 → ∀ p ∈ primeBin (blockCut z i (b+1)) (blockCut z i b),
      (D:ℝ)-refinedLowerDeficit n (b-32) ≤ scaledMain D p (C p) := by
    intro b hb hbt p hp
    have hidx := block_index_eq hz (show 0 < i by omega) (show 0 < b by omega) hp
    have hp₁ : (1:ℝ) < p := by exact_mod_cast (mem_primeBin.mp hp).1.one_lt
    have hready := candidate_height_branch hz hn hi hb hbt hp hlog
    simpa only [C,lowerChild,hidx] using hL hp₁ hready (by omega) (by omega)
  have hcost := block_chain_cost hz (show 0 < i by omega) ht hbig
    (scaledMain D a (upperSweepAnchor z i)-(D:ℝ)) (highSeedExcess 688) (fun b => refinedLowerDeficit n (b-32))
    (fun p => (D:ℝ)-scaledMain D p (C p)) hanchor
    (fun k hk p hp => by
      exact sub_le_comm.mp (hc (i+k) (by omega) (by omega) p hp))
  rw [← scaled_upper_chain ha haz] at hcost
  have hrow := (Nat.cast_le (α:=ℝ)).mpr (refined_upper_excess_bound hn hi ht)
  push_cast only [Nat.cast_add,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hrow hcost
  have hbd := hcost.trans hrow
  rw [mul_comm (refinedCandidateExcess n i:ℝ)] at hbd
  have hmain := le_of_mul_le_mul_left hbd (by positivity : 0 < ((32:ℝ)*i)^2)
  change scaledMain D z (primeChain a z (upperSweepAnchor z i) C) ≤ _
  linarith only [hmain]

theorem refined_upper_main {n : ℕ} (hn : n ≤ 4) {z : ℝ} {i : ℕ} (hz : 1 < z)
    (hlog : UpperHeightReady z i n) (hi : 257 ≤ i) (ht : i ≤ 975) :
    scaledMain D z (extendedUpper n z i) ≤ (D:ℝ)+refinedIterExcess n i := by
  induction n generalizing z i with
  | zero =>
    have hl : 600001 ≤ Real.log z := hlog
    have hx := (Real.le_log_iff_exp_le (by linarith : 0 < z)).mp hl
    have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1:ℝ)) (Real.exp_pos 600000).le
    rw [← Real.exp_add] at he
    norm_num at he
    have hbig : Real.exp 600000+1 ≤ z := by
      linarith only [hx,he,Real.one_le_exp (by norm_num : (0:ℝ) ≤ 600000)]
    exact high_short_seed_main hbig hi ht
  | succ n ih =>
    by_cases h : 321 ≤ i ∧ i ≤ 688 ∧ Pass142.candidateExcess n i ≤ Pass142.iterExcess n i
    · rw [extendedUpper_succ,refinedIterExcess_succ,if_pos h,if_pos h]
      have hn' : n < 4 := by omega
      exact refined_candidate_main hn'
        (refined_lower_main hn' (fun hz hr hi ht => ih hn'.le hz hr hi ht))
        hz (selected_height_ready h hlog) h.1 h.2.1
    · rw [extendedUpper_succ,refinedIterExcess_succ,if_neg h,if_neg h]
      exact ih (by omega) hz (carried_height_ready h hlog) hi ht

end
end TwinJacobsthal.Pass143

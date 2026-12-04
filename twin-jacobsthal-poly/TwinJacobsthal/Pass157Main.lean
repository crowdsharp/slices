import TwinJacobsthal.Pass157Schedule
import TwinJacobsthal.Pass157MeshTransfer

namespace TwinJacobsthal.Pass157
open Pass126 Pass127 Pass128 Pass129 Pass133 Pass138 Pass139 Pass140 Pass146 Pass149 Pass153 Pass154 Pass156 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 18000

private theorem seed_main_at_cutoff {z : ℝ} (hz : 1 < z) {b : ℕ} (hi : 65 ≤ b) (ht : b ≤ 975)
    {high : Bool} (h : (cutoff high:ℝ) ≤ Real.log z) :
    scaledMain D z (strictSeed z (Pass146.shortLevel z b)).upper.weights ≤ (D:ℝ)+seedBound high b := by
  cases high
  · have hbig := cutoff_low_exp hz h
    have hlow : Real.exp 6000 ≤ z := by
      linarith only [hbig, Real.exp_le_exp.mpr (by norm_num : (6000:ℝ) ≤ 30000)]
    simpa only [seedBound, Bool.false_eq_true, if_false] using Pass146.short_seed_main hlow hi ht
  · have hlog : 600001 ≤ Real.log z := by simpa only [cutoff, if_true, Nat.cast_ofNat] using h
    have h₀ : Real.exp 600001 ≤ z := (Real.le_log_iff_exp_le (by linarith)).mp hlog
    have he : Real.exp 600000 * Real.exp 1 = Real.exp 600001 := by rw [← Real.exp_add]; norm_num
    have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 1) (Real.exp_pos 600000).le
    rw [he] at h₁
    have hbig : Real.exp 600000+1 ≤ z := by
      linarith [Real.one_le_exp (show (0:ℝ) ≤ 600000 by norm_num)]
    simpa only [seedBound, if_true] using high_seed_main hbig hi ht

variable {S : SweepSchedule} {C : RefinedSchedule} {loss depth : ℕ} {Q : QuarterCosts}
variable (Hloss : ∀ {a : ℝ} (ha : 19 ≤ a), 30000 ≤ Real.log a →
  (D:ℝ)-scaledMain D a (terminalLower a ha).weights ≤ 5061)

private theorem transfer_branch_height {z : ℝ} {i b p t s : ℕ} (hz : 1 < z) (hi : 0 < i)
    (hb : 0 < b) (hp : p ∈ primeBin (blockCut z i (b+1)) (blockCut z i b))
    (hm : (b+1)*t ≤ i*s) (hl : (s:ℝ) ≤ Real.log z) : (t:ℝ) ≤ Real.log (p:ℝ) := by
  have h₁ : ((b:ℝ)+1)*(t:ℝ) ≤ (i:ℝ)*(s:ℝ) := by exact_mod_cast hm
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
  exact le_of_mul_le_mul_left (h₂.trans (block_branch_logs hz hi hb hp).1) (by positivity)

include Hloss in
theorem quarter_lower_main (HC : TerminalScheduleCertificate C S loss depth) (HQ : Q.Certified C S depth) {n : ℕ} (hn : n < depth)
    (hU : ∀ {z : ℝ} {i : ℕ}, 1 < z → ((C.upperData n i).2:ℝ) ≤ Real.log z → 65 ≤ i → i ≤ 975 →
      scaledMain D z (scheduledUpper S n z i) ≤ (D:ℝ)+Q.bound C n i ∧
        SieveUpper (strictSievePrimes z) (scheduledUpper S n z i))
    {z : ℝ} {i : ℕ} (hz : 1 < z) (hlog : (C.lowerHeight n i:ℝ) ≤ Real.log z)
    (hi : 97 ≤ i) (ht : i ≤ 1008) :
    (D:ℝ)-Q.lowerBound C n i ≤ scaledMain D z (lowerWith (scheduledUpper S n) z i) ∧
      SieveLower (strictSievePrimes z) (lowerWith (scheduledUpper S n) z i) := by
  let a := blockCut z i 1008
  have hlarge : Real.exp 30000+1 ≤ a := by
    apply blockCut_sweep hz (by decide)
    have h : (30001:ℝ)*1008 ≤ (i:ℝ)*(C.lowerHeight n i:ℝ) := by
      exact_mod_cast terminal_lower_anchor_height HC hn hi ht
    exact h.trans (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _))
  have ha : 19 ≤ a := by linarith [Real.add_one_le_exp (30000:ℝ)]
  have haz : a ≤ z := blockCut_le_root hz.le (by omega) ht
  let anchor := (terminalLower a ha).weights
  have he : lowerWith (scheduledUpper S n) z i=primeChain a z anchor (lowerChild (scheduledUpper S n) z i) := by
    simp only [lowerWith,a,anchor,dif_pos ha]
  have hloga : 30000 ≤ Real.log a :=
    (Real.le_log_iff_exp_le (by linarith : 0 < a)).mpr (by linarith only [hlarge])
  have hanchor : (D:ℝ)-scaledMain D a anchor ≤ 5061 := Hloss ha hloga
  have hc : ∀ b, i ≤ b → b < 1008 → ∀ p ∈ primeBin (blockCut z i (b+1)) (blockCut z i b),
      scaledMain D p (lowerChild (scheduledUpper S n) z i p) ≤ (D:ℝ)+Q.lowerErrors C n b ∧
        SieveUpper (strictSievePrimes (p:ℝ)) (lowerChild (scheduledUpper S n) z i p) := by
    intro b hb hbt p hp
    have hidx := block_index_eq hz (show 0 < i by omega) (show 0 < b by omega) hp
    have hp₁ : (1:ℝ) < p := by exact_mod_cast (mem_primeBin.mp hp).1.one_lt
    have hready := transfer_branch_height hz (by omega : 0 < i) (by omega : 0 < b) hp
      (terminal_lower_child_height HC hn hi hb hbt) hlog
    simpa only [lowerChild,hidx] using hU hp₁ hready (by omega) (by omega)
  have hcost := refined_block_chain_cost hz (show 0 < i by omega) ht hlarge
    ((D:ℝ)-scaledMain D a anchor) 5061 (Q.lowerErrors C n)
    (fun p => scaledMain D p (lowerChild (scheduledUpper S n) z i p)-D) hanchor
    (fun k hk p hp => by
      exact sub_le_iff_le_add.mpr (by
        simpa only [add_comm] using (hc (i+k) (by omega) (by omega) p hp).1))
  rw [← scaled_lower_chain (by linarith : 5 ≤ a) haz] at hcost
  have hrow := (Nat.cast_le (α:=ℝ)).mpr (lower_cost HQ hn hi ht)
  push_cast only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hrow hcost
  have hbd := hcost.trans hrow
  rw [mul_comm (Q.lowerBound C n i:ℝ)] at hbd
  have hmain := le_of_mul_le_mul_left hbd (by positivity : 0 < ((32:ℝ)*(4*i))^2)
  rw [he]
  refine ⟨by linarith only [hmain],?_⟩
  apply primeChain_lower (by linarith : 5 ≤ a) haz _ _ (terminal_lower_sign ha)
  intro p hp
  obtain ⟨b,hb,hbt,hbp⟩ := block_slab_bin hz (by omega) ht hp
  exact (hc b hb hbt p hbp).2

private theorem quarter_candidate_main (HC : TerminalScheduleCertificate C S loss depth) (HQ : Q.Certified C S depth) {n : ℕ} (hn : n < depth)
    (hL : ∀ {z : ℝ} {i : ℕ}, 1 < z → (C.lowerHeight n i:ℝ) ≤ Real.log z → 97 ≤ i → i ≤ 1008 →
      (D:ℝ)-Q.lowerBound C n i ≤ scaledMain D z (lowerWith (scheduledUpper S n) z i) ∧
        SieveLower (strictSievePrimes z) (lowerWith (scheduledUpper S n) z i))
    {z : ℝ} {i : ℕ} (hz : 1 < z) (hlog : (C.candidateHeight n i:ℝ) ≤ Real.log z)
    (hi : 129 ≤ i) (ht : i ≤ 688) :
    scaledMain D z (upperSweepCandidate (scheduledUpper S n) z i) ≤ (D:ℝ)+Q.candidateBound C n i ∧
      SieveUpper (strictSievePrimes z) (upperSweepCandidate (scheduledUpper S n) z i) := by
  let a := blockCut z i 688
  have ha₁ : 1 < a := by
    unfold a blockCut meshCut
    exact Real.one_lt_rpow hz (by positivity)
  have hbig : Real.exp 30000+1 ≤ a := cutoff_low_exp ha₁ (refined_upper_anchor_log hz (by omega) hlog)
  have ha : 5 ≤ a := by linarith [Real.add_one_le_exp (30000:ℝ)]
  have haz : a ≤ z := blockCut_le_root hz.le (by omega) ht
  have hanchor := refined_anchor_main hz (by omega : 0 < i) hlog
  let child := lowerChild (lowerWith (scheduledUpper S n)) z i
  have hc : ∀ b, i ≤ b → b < 688 → ∀ p ∈ primeBin (blockCut z i (b+1)) (blockCut z i b),
      (D:ℝ)-Q.lowerBound C n (b-32) ≤ scaledMain D p (child p) ∧
        SieveLower (strictSievePrimes (p:ℝ)) (child p) := by
    intro b hb hbt p hp
    have hidx := block_index_eq hz (show 0 < i by omega) (show 0 < b by omega) hp
    have hp₁ : (1:ℝ) < p := by exact_mod_cast (mem_primeBin.mp hp).1.one_lt
    have hready := terminal_upper_child_log hz HC hn hi hb hbt hp hlog
    simpa only [child,lowerChild,hidx] using hL hp₁ hready (by omega) (by omega)
  have hcost := refined_block_chain_cost hz (show 0 < i by omega) ht hbig
    (scaledMain D a (sweepAnchor z i)-(D:ℝ)) (C.anchorBound n i) (Q.upperErrors C n)
    (fun p => (D:ℝ)-scaledMain D p (child p)) hanchor
    (fun k hk p hp => by
      exact sub_le_comm.mp (hc (i+k) (by omega) (by omega) p hp).1)
  rw [← scaled_upper_chain ha haz] at hcost
  have hrow := (Nat.cast_le (α:=ℝ)).mpr (upper_cost HQ hn hi ht)
  push_cast only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hrow hcost
  have hbd := hcost.trans hrow
  rw [mul_comm (Q.candidateBound C n i:ℝ)] at hbd
  have hmain := le_of_mul_le_mul_left hbd (by positivity : 0 < ((32:ℝ)*(4*i))^2)
  change scaledMain D z (primeChain a z (sweepAnchor z i) child) ≤ _ ∧
    SieveUpper (strictSievePrimes z) (primeChain a z (sweepAnchor z i) child)
  refine ⟨by linarith only [hmain],?_⟩
  apply primeChain_upper ha haz
  · exact (strictSeed a (Pass146.shortLevel a 688)).upper.certificate.upper
  · intro p hp
    obtain ⟨b,hb,hbt,hbp⟩ := block_slab_bin hz (by omega) ht hp
    exact (hc b hb hbt p hbp).2

include Hloss in
theorem scheduled_upper_quarter_main (HC : TerminalScheduleCertificate C S loss depth) (HQ : Q.Certified C S depth)
    {n : ℕ} (hn : n ≤ depth) {z : ℝ} {i : ℕ} (hz : 1 < z)
    (hlog : ((C.upperData n i).2:ℝ) ≤ Real.log z) (hi : 65 ≤ i) (ht : i ≤ 975) :
    scaledMain D z (scheduledUpper S n z i) ≤ (D:ℝ)+Q.bound C n i ∧
      SieveUpper (strictSievePrimes z) (scheduledUpper S n z i) := by
  induction n generalizing z i with
  | zero =>
    simp only [RefinedSchedule.upperData, ne_eq, not_true_eq_false, false_and, if_false] at hlog
    simp only [QuarterCosts.bound, ne_eq, not_true_eq_false, false_and, if_false]
    exact ⟨seed_main_at_cutoff hz hi ht hlog,
      (strictSeed z (Pass146.shortLevel z i)).upper.certificate.upper⟩
  | succ n ih =>
    have hn' : n < depth := by omega
    have hdata := terminal_data_succ (b:=i) HC hn'
    rw [scheduledUpper_succ,bound_succ (b:=i) HQ hn']
    rw [hdata] at hlog
    by_cases h : S.Select n i (S.upperData n i).1
    · simp only [if_pos h,Prod.fst,Prod.snd] at hlog ⊢
      exact quarter_candidate_main HC HQ hn'
        (quarter_lower_main Hloss HC HQ hn' (fun hz hr hi ht => ih hn'.le hz hr hi ht))
        hz hlog h.1 h.2.1
    · simp only [if_neg h] at hlog ⊢
      exact ih hn'.le hz hlog hi ht

end
end TwinJacobsthal.Pass157

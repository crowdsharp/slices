import TwinJacobsthal.Pass146Schedule
import TwinJacobsthal.Pass140Sweeps

namespace TwinJacobsthal.Pass146
open Pass126 Pass127 Pass128 Pass129 Pass133 Pass138 Pass139 Pass140 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 1500000

def sweepAnchor (z : ℝ) (i : ℕ) : Finset ℕ → ℚ :=
  let a := blockCut z i 688
  (strictSeed a (shortLevel a 688)).upper.weights

def upperSweepCandidate (U : ℝ → ℕ → Finset ℕ → ℚ) (z : ℝ) (i : ℕ) : Finset ℕ → ℚ :=
  primeChain (blockCut z i 688) z (sweepAnchor z i) (lowerChild (lowerWith U) z i)

variable {S : SweepSchedule} {depth : ℕ}

/-- Each stage carries the preceding weights unless both its excess and its branch
height satisfy the schedule's selection test. -/
def scheduledUpper (S : SweepSchedule) (n : ℕ) : ℝ → ℕ → Finset ℕ → ℚ :=
  Nat.rec (fun z i => (strictSeed z (shortLevel z i)).upper.weights)
    (fun k prior z i =>
      if S.Select k i (S.upperData k i).1 then upperSweepCandidate prior z i
      else prior z i) n

theorem scheduledUpper_succ (S : SweepSchedule) (n : ℕ) (z : ℝ) (i : ℕ) :
    scheduledUpper S (n+1) z i =
      if S.Select n i (S.upperData n i).1 then upperSweepCandidate (scheduledUpper S n) z i
      else scheduledUpper S n z i := rfl

def UpperReady (S : SweepSchedule) (z : ℝ) (n i : ℕ) : Prop :=
  ((S.upperData n i).2:ℝ) ≤ Real.log z

def LowerReady (S : SweepSchedule) (z : ℝ) (n i : ℕ) : Prop :=
  (S.lowerHeight n i:ℝ) ≤ Real.log z

def CandidateReady (S : SweepSchedule) (z : ℝ) (n i : ℕ) : Prop :=
  (S.candidateHeight n i:ℝ) ≤ Real.log z

theorem lower_block_high (H : S.Certified depth) {z : ℝ} {n i : ℕ} (hz : 1 < z)
    (hn : n < depth) (hi : 97 ≤ i) (ht : i ≤ 1008) (hr : LowerReady S z n i) :
    Real.exp 30000+1 ≤ blockCut z i 1008 := by
  apply blockCut_sweep hz (by decide)
  have h : (30001:ℝ)*1008 ≤ (i:ℝ)*(S.lowerHeight n i:ℝ) := by
    exact_mod_cast lower_height_anchor H hn hi ht
  exact h.trans (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _))

theorem candidate_block_high (H : S.Certified depth) {z : ℝ} {n i : ℕ} (hz : 1 < z)
    (hn : n < depth) (hi : 129 ≤ i) (ht : i ≤ 688) (hr : CandidateReady S z n i) :
    Real.exp 30000+1 ≤ blockCut z i 688 := by
  apply blockCut_sweep hz (by decide)
  have h : (30001:ℝ)*688 ≤ (i:ℝ)*(S.candidateHeight n i:ℝ) := by
    exact_mod_cast candidate_height_anchor H hn hi ht
  exact h.trans (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _))

private theorem transfer_branch_height {z : ℝ} {i b p t s : ℕ} (hz : 1 < z) (hi : 0 < i)
    (hb : 0 < b) (hp : p ∈ primeBin (blockCut z i (b+1)) (blockCut z i b))
    (hm : (b+1)*t ≤ i*s) (hl : (s:ℝ) ≤ Real.log z) : (t:ℝ) ≤ Real.log (p:ℝ) := by
  have h₁ : ((b:ℝ)+1)*(t:ℝ) ≤ (i:ℝ)*(s:ℝ) := by exact_mod_cast hm
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
  exact le_of_mul_le_mul_left (h₂.trans (block_branch_logs hz hi hb hp).1) (by positivity)

theorem lower_height_branch {z : ℝ} {n i b p : ℕ} (hz : 1 < z) (H : S.Certified depth) (hn : n < depth)
    (hi : 97 ≤ i) (hb : i ≤ b) (ht : b < 1008)
    (hp : p ∈ primeBin (blockCut z i (b+1)) (blockCut z i b))
    (hr : LowerReady S z n i) : UpperReady S (p:ℝ) n (b-32) :=
  transfer_branch_height hz (by omega) (by omega) hp (lower_height_child H hn hi hb ht) hr

theorem candidate_height_branch {z : ℝ} {n i b p : ℕ} (hz : 1 < z) (H : S.Certified depth) (hn : n < depth)
    (hi : 129 ≤ i) (hb : i ≤ b) (ht : b < 688)
    (hp : p ∈ primeBin (blockCut z i (b+1)) (blockCut z i b))
    (hr : CandidateReady S z n i) : LowerReady S (p:ℝ) n (b-32) :=
  transfer_branch_height hz (by omega) (by omega) hp (candidate_height_child H hn hi hb ht) hr

private theorem lower_main_sign (H : S.Certified depth) {n : ℕ} (hn : n < depth)
    (hU : ∀ {z : ℝ} {i : ℕ}, 1 < z → UpperReady S z n i → 65 ≤ i → i ≤ 975 →
      scaledMain D z (scheduledUpper S n z i) ≤ (D:ℝ)+(S.upperData n i).1 ∧
        SieveUpper (strictSievePrimes z) (scheduledUpper S n z i))
    {z : ℝ} {i : ℕ} (hz : 1 < z) (hlog : LowerReady S z n i)
    (hi : 97 ≤ i) (ht : i ≤ 1008) :
    (D:ℝ)-S.lowerDeficit n i ≤ scaledMain D z (lowerWith (scheduledUpper S n) z i) ∧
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
      scaledMain D p (lowerChild (scheduledUpper S n) z i p) ≤ (D:ℝ)+(S.upperData n (b-32)).1 ∧
        SieveUpper (strictSievePrimes (p:ℝ)) (lowerChild (scheduledUpper S n) z i p) := by
    intro b hb hbt p hp
    have hidx := block_index_eq hz (show 0 < i by omega) (show 0 < b by omega) hp
    have hp₁ : (1:ℝ) < p := by exact_mod_cast (mem_primeBin.mp hp).1.one_lt
    have hready := lower_height_branch hz H hn hi hb hbt hp hlog
    simpa only [lowerChild,hidx] using hU hp₁ hready (by omega) (by omega)
  have hcost := sweep_block_chain_cost hz (show 0 < i by omega) ht hlarge
    ((D:ℝ)-scaledMain D a anchor) 80000 (fun b => (S.upperData n (b-32)).1)
    (fun p => scaledMain D p (lowerChild (scheduledUpper S n) z i p)-D) hanchor
    (fun k hk p hp => by
      exact sub_le_iff_le_add.mpr (by
        simpa only [add_comm] using (hc (i+k) (by omega) (by omega) p hp).1))
  rw [← scaled_lower_chain (by linarith : 5 ≤ a) haz] at hcost
  have hrow := (Nat.cast_le (α:=ℝ)).mpr (lower_cost H hn hi ht)
  push_cast only [Nat.cast_add,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hrow hcost
  have hbd := hcost.trans hrow
  rw [mul_comm (S.lowerDeficit n i:ℝ)] at hbd
  have hmain := le_of_mul_le_mul_left hbd (by positivity : 0 < ((32:ℝ)*i)^2)
  rw [he]
  refine ⟨by linarith only [hmain],?_⟩
  apply primeChain_lower (by linarith : 5 ≤ a) haz _ _ (terminal_lower_sign ha)
  intro p hp
  obtain ⟨b,hb,hbt,hbp⟩ := block_slab_bin hz (by omega) ht hp
  exact (hc b hb hbt p hbp).2

private theorem candidate_main_sign (H : S.Certified depth) {n : ℕ} (hn : n < depth)
    (hL : ∀ {z : ℝ} {i : ℕ}, 1 < z → LowerReady S z n i → 97 ≤ i → i ≤ 1008 →
      (D:ℝ)-S.lowerDeficit n i ≤ scaledMain D z (lowerWith (scheduledUpper S n) z i) ∧
        SieveLower (strictSievePrimes z) (lowerWith (scheduledUpper S n) z i))
    {z : ℝ} {i : ℕ} (hz : 1 < z) (hlog : CandidateReady S z n i)
    (hi : 129 ≤ i) (ht : i ≤ 688) :
    scaledMain D z (upperSweepCandidate (scheduledUpper S n) z i) ≤ (D:ℝ)+S.candidateExcess n i ∧
      SieveUpper (strictSievePrimes z) (upperSweepCandidate (scheduledUpper S n) z i) := by
  let a := blockCut z i 688
  have hbig : Real.exp 30000+1 ≤ a := candidate_block_high H hz hn hi ht hlog
  have ha : 5 ≤ a := by linarith [Real.add_one_le_exp (30000:ℝ)]
  have haz : a ≤ z := blockCut_le_root hz.le (by omega) ht
  have hanchor : scaledMain D a (sweepAnchor z i)-(D:ℝ) ≤ seedExcess 688 := by
    have h := short_seed_main (z:=a) (by
      linarith only [hbig,Real.exp_le_exp.mpr (by norm_num : (6000:ℝ) ≤ 30000)]) (b:=688) (by decide) (by decide)
    exact sub_le_iff_le_add.mpr (by simpa only [add_comm] using h)
  let C := lowerChild (lowerWith (scheduledUpper S n)) z i
  have hc : ∀ b, i ≤ b → b < 688 → ∀ p ∈ primeBin (blockCut z i (b+1)) (blockCut z i b),
      (D:ℝ)-S.lowerDeficit n (b-32) ≤ scaledMain D p (C p) ∧
        SieveLower (strictSievePrimes (p:ℝ)) (C p) := by
    intro b hb hbt p hp
    have hidx := block_index_eq hz (show 0 < i by omega) (show 0 < b by omega) hp
    have hp₁ : (1:ℝ) < p := by exact_mod_cast (mem_primeBin.mp hp).1.one_lt
    have hready := candidate_height_branch hz H hn hi hb hbt hp hlog
    simpa only [C,lowerChild,hidx] using hL hp₁ hready (by omega) (by omega)
  have hcost := sweep_block_chain_cost hz (show 0 < i by omega) ht hbig
    (scaledMain D a (sweepAnchor z i)-(D:ℝ)) (seedExcess 688) (fun b => S.lowerDeficit n (b-32))
    (fun p => (D:ℝ)-scaledMain D p (C p)) hanchor
    (fun k hk p hp => by
      exact sub_le_comm.mp (hc (i+k) (by omega) (by omega) p hp).1)
  rw [← scaled_upper_chain ha haz] at hcost
  have hrow := (Nat.cast_le (α:=ℝ)).mpr (candidate_cost H hn hi ht)
  push_cast only [Nat.cast_add,Nat.cast_sum,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hrow hcost
  have hbd := hcost.trans hrow
  rw [mul_comm (S.candidateExcess n i:ℝ)] at hbd
  have hmain := le_of_mul_le_mul_left hbd (by positivity : 0 < ((32:ℝ)*i)^2)
  change scaledMain D z (primeChain a z (sweepAnchor z i) C) ≤ _ ∧
    SieveUpper (strictSievePrimes z) (primeChain a z (sweepAnchor z i) C)
  refine ⟨by linarith only [hmain],?_⟩
  apply primeChain_upper ha haz
  · exact (strictSeed a (shortLevel a 688)).upper.certificate.upper
  · intro p hp
    obtain ⟨b,hb,hbt,hbp⟩ := block_slab_bin hz (by omega) ht hp
    exact (hc b hb hbt p hbp).2

theorem log_high_of_base {z : ℝ} (hz : 1 < z) (hl : 30001 ≤ Real.log z) :
    Real.exp 30000+1 ≤ z := by
  have hx := (Real.le_log_iff_exp_le (by linarith : 0 < z)).mp hl
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1:ℝ)) (Real.exp_pos 30000).le
  rw [← Real.exp_add] at he
  norm_num at he
  linarith only [hx,he,Real.one_le_exp (by norm_num : (0:ℝ) ≤ 30000)]

theorem scheduled_upper_main_sign (H : S.Certified depth) {n : ℕ} (hn : n ≤ depth)
    {z : ℝ} {i : ℕ} (hz : 1 < z) (hlog : UpperReady S z n i) (hi : 65 ≤ i) (ht : i ≤ 975) :
    scaledMain D z (scheduledUpper S n z i) ≤ (D:ℝ)+(S.upperData n i).1 ∧
      SieveUpper (strictSievePrimes z) (scheduledUpper S n z i) := by
  induction n generalizing z i with
  | zero =>
    have hbig := log_high_of_base hz (show 30001 ≤ Real.log z from hlog)
    have hlow : Real.exp 6000 ≤ z := by
      linarith only [hbig,Real.exp_le_exp.mpr (by norm_num : (6000:ℝ) ≤ 30000)]
    exact ⟨short_seed_main hlow hi ht,(strictSeed z (shortLevel z i)).upper.certificate.upper⟩
  | succ n ih =>
    have hstep := upperData_succ (i:=i) H (show n < depth by omega)
    by_cases h : S.Select n i (S.upperData n i).1
    · rw [scheduledUpper_succ,hstep,if_pos h,if_pos h]
      have hn' : n < depth := by omega
      have hready : CandidateReady S z n i := by
        simpa only [UpperReady,CandidateReady,hstep,if_pos h] using hlog
      exact candidate_main_sign H hn'
        (lower_main_sign H hn' (fun hz hr hi ht => ih hn'.le hz hr hi ht))
        hz hready h.1 h.2.1
    · rw [scheduledUpper_succ,hstep,if_neg h,if_neg h]
      apply ih (by omega) hz _ hi ht
      simpa only [UpperReady,hstep,if_neg h] using hlog

end
end TwinJacobsthal.Pass146

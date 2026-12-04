import TwinJacobsthal.Pass146SweepWeights
import TwinJacobsthal.Pass146BudgetBasics

namespace TwinJacobsthal.Pass146
open Pass126 Pass127 Pass128 Pass129 Pass133 Pass138 Pass139 Pass140
noncomputable section
set_option maxHeartbeats 5000000

def scheduleBudget (n : ℕ) : ℝ :=
  Nat.rec 1 (fun _ b => 145+63800*b) n

private theorem upper_budget_succ (n : ℕ) :
    scheduleBudget (n+1) = 145+63800*scheduleBudget n := rfl

private theorem upper_budget_nonneg (n : ℕ) : 0 ≤ scheduleBudget n := by
  induction n with
  | zero => norm_num [scheduleBudget]
  | succ n ih => rw [upper_budget_succ]; positivity

private theorem full_chain_norm_le {z : ℝ} (hz : 1 < z) {i a : ℕ} (hi : 32 ≤ i) (ha : i ≤ a)
    (ha₅ : 5 ≤ blockCut z i a) (anchor : Finset ℕ → ℚ) (U : ℝ → ℕ → Finset ℕ → ℚ)
    {A B C M : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hanchor : fullNorm (blockCut z i a) anchor ≤ A*scheduleScale z i)
    (hmass : primeBinMass (blockCut z i a) z ≤ M)
    (hV : ∀ p ∈ primeBin (blockCut z i a) z, sieveV p ≤ C*sieveV z)
    (hchild : ∀ b, i ≤ b → b < a → ∀ p ∈ primeBin (blockCut z i (b+1)) (blockCut z i b),
      fullNorm p (U p (b-32)) ≤ B*scheduleScale p (b-32)) :
    fullNorm z (primeChain (blockCut z i a) z anchor (lowerChild U z i)) ≤
      (A+B*C*M)*scheduleScale z i := by
  let cut := blockCut z i a
  have hcut := blockCut_le_root hz.le (by omega : 0 < i) ha
  rw [full_primeChain_norm ha₅ hcut]
  have hpoint : ∀ p ∈ primeBin cut z,
      fullNorm p (lowerChild U z i p) ≤ (B*C*scheduleScale z i)/(p:ℝ) := by
    intro p hp
    obtain ⟨b,hb,hbt,hbp⟩ := block_slab_bin hz (by omega : 0 < i) ha hp
    have hidx := block_index_eq hz (show 0 < i by omega) (show 0 < b by omega) hbp
    have hp₀ : (0:ℝ) < p := by exact_mod_cast (mem_primeBin.mp hp).1.pos
    have hL : (p:ℝ)^(((b-32:ℕ):ℝ)/32) ≤ z^((i:ℝ)/32)/(p:ℝ) := by
      have h := block_child_level hz (show 0 < i by omega) (show 32 ≤ b by omega) hbp
      unfold dividedLevel at h
      push_cast at h
      convert h using 1
      congr 1
      ring
    have hval := mul_le_mul hL (hV p hp) (sieveV_pos _).le (by positivity)
    rw [lowerChild,hidx]
    apply (hchild b hb hbt p hbp).trans
    have hm := mul_le_mul_of_nonneg_left hval (div_nonneg hB (by norm_num : (0:ℝ) ≤ 10^76))
    unfold scheduleScale
    convert hm using 1 <;> ring
  have hs : (∑ p ∈ primeBin cut z,2*fullNorm p (lowerChild U z i p)) ≤ (B*C*scheduleScale z i)*M := calc
    _ ≤ ∑ p ∈ primeBin cut z,2*((B*C*scheduleScale z i)/(p:ℝ)) :=
      Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (hpoint p hp) (by norm_num))
    _ = (B*C*scheduleScale z i)*primeBinMass cut z := by
      rw [primeBinMass,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (mul_nonneg (mul_nonneg hB hC) (scheduleScale_nonneg hz _))
  calc
    _ ≤ A*scheduleScale z i+(B*C*scheduleScale z i)*M := add_le_add hanchor hs
    _ = _ := by ring

variable {S : SweepSchedule} {depth : ℕ}

private theorem lower_norm {n : ℕ} (H : S.Certified depth) (hn : n < depth)
    (hU : ∀ {z : ℝ} {i : ℕ}, 1 < z → UpperReady S z n i → 65 ≤ i → i ≤ 975 →
      fullNorm z (scheduledUpper S n z i) ≤ scheduleBudget n*scheduleScale z i)
    {z : ℝ} {i : ℕ} (hz : 1 < z) (hlog : LowerReady S z n i) (hi : 97 ≤ i) (ht : i ≤ 1008) :
    fullNorm z (lowerWith (scheduledUpper S n) z i) ≤ (1+550*scheduleBudget n)*scheduleScale z i := by
  let a := blockCut z i 1008
  have hbig : Real.exp 30000+1 ≤ a := lower_block_high H hz hn hi ht hlog
  have ha : 19 ≤ a := by linarith [Real.add_one_le_exp (30000:ℝ)]
  have hslab := lower_slab_bounds hz hi ht hbig
  rw [lowerWith,dif_pos (show 19 ≤ blockCut z i 1008 from ha)]
  have h := full_chain_norm_le hz (show 32 ≤ i by omega) ht (show 5 ≤ a by linarith)
    (terminalLower a ha).weights (scheduledUpper S n) (B:=scheduleBudget n) (C:=110) (M:=5) (A:=1)
    (upper_budget_nonneg n) (by norm_num)
    (by simpa using lower_anchor_norm hz hi ht hbig ha) hslab.1
    (fun p hp => hslab.2 (mem_primeBin.mp hp).2.1 (mem_primeBin.mp hp).2.2.le)
    (fun b hb hbt p hp => by
      have hp₁ : (1:ℝ) < p := by exact_mod_cast (mem_primeBin.mp hp).1.one_lt
      exact hU hp₁ (lower_height_branch hz H hn hi hb hbt hp hlog) (by omega) (by omega))
  convert h using 1
  ring

private theorem candidate_norm {n : ℕ} (H : S.Certified depth) (hn : n < depth)
    (hU : ∀ {z : ℝ} {i : ℕ}, 1 < z → UpperReady S z n i → 65 ≤ i → i ≤ 975 →
      fullNorm z (scheduledUpper S n z i) ≤ scheduleBudget n*scheduleScale z i)
    {z : ℝ} {i : ℕ} (hz : 1 < z) (hlog : CandidateReady S z n i) (hi : 129 ≤ i) (ht : i ≤ 688) :
    fullNorm z (upperSweepCandidate (scheduledUpper S n) z i) ≤ scheduleBudget (n+1)*scheduleScale z i := by
  let a := blockCut z i 688
  have hbig : Real.exp 30000+1 ≤ a := candidate_block_high H hz hn hi ht hlog
  have ha : 5 ≤ a := by linarith [Real.add_one_le_exp (30000:ℝ)]
  have hslab := upper_slab_bounds hz hi ht hbig
  have h := full_chain_norm_le hz (show 32 ≤ i by omega) ht ha
    (sweepAnchor z i) (lowerWith (scheduledUpper S n)) (B:=1+550*scheduleBudget n) (C:=29) (M:=4) (A:=29)
    (by linarith only [upper_budget_nonneg n]) (by norm_num)
    (upper_anchor_norm hz hi ht hbig) hslab.1
    (fun p hp => hslab.2 (mem_primeBin.mp hp).2.1 (mem_primeBin.mp hp).2.2.le)
    (fun b hb hbt p hp => by
      have hp₁ : (1:ℝ) < p := by exact_mod_cast (mem_primeBin.mp hp).1.one_lt
      exact lower_norm H hn hU hp₁ (candidate_height_branch hz H hn hi hb hbt hp hlog) (by omega) (by omega))
  unfold upperSweepCandidate
  rw [upper_budget_succ]
  convert h using 1
  ring

theorem scheduled_upper_norm (H : S.Certified depth) {n : ℕ} (hn : n ≤ depth)
    {z : ℝ} {i : ℕ} (hz : 1 < z) (hlog : UpperReady S z n i) (hi : 65 ≤ i) (ht : i ≤ 975) :
    fullNorm z (scheduledUpper S n z i) ≤ scheduleBudget n*scheduleScale z i := by
  induction n generalizing z i with
  | zero =>
    rw [show scheduleBudget 0 = (1:ℝ) by rfl,one_mul]
    have hl : 30001 ≤ Real.log z := hlog
    exact seed_norm_le hz (by linarith only [hl]) (by omega)
  | succ n ih =>
    have hstep := upperData_succ (i:=i) H (show n < depth by omega)
    by_cases h : S.Select n i (S.upperData n i).1
    · rw [scheduledUpper_succ,if_pos h]
      have hready : CandidateReady S z n i := by
        simpa only [UpperReady,CandidateReady,hstep,if_pos h] using hlog
      exact candidate_norm H (by omega) (fun hz hr hi ht => ih (by omega) hz hr hi ht)
        hz hready h.1 h.2.1
    · rw [scheduledUpper_succ,if_neg h]
      have hready : UpperReady S z n i := by
        simpa only [UpperReady,hstep,if_neg h] using hlog
      apply (ih (by omega) hz hready hi ht).trans
      apply mul_le_mul_of_nonneg_right _ (scheduleScale_nonneg hz _)
      rw [upper_budget_succ]
      linarith only [upper_budget_nonneg n]

theorem scheduleBudget_le_thirteen {n : ℕ} (hn : n ≤ 13) :
    scheduleBudget n ≤ (3:ℝ)*10^62 := by
  have hm : Monotone scheduleBudget := by
    apply monotone_nat_of_le_succ
    intro k
    rw [upper_budget_succ]
    linarith only [upper_budget_nonneg k]
  apply (hm hn).trans
  change (145+63800*(145+63800*(145+63800*(145+63800*(145+63800*(145+63800*(145+63800*(145+63800*(145+63800*(145+63800*(145+63800*(145+63800*(145+63800*(1:ℝ)))))))))))))) ≤ (3:ℝ)*10^62
  norm_num

end
end TwinJacobsthal.Pass146

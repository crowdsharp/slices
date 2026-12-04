import TwinJacobsthal.Pass142Sweeps
import TwinJacobsthal.Pass142BudgetBasics

namespace TwinJacobsthal.Pass142
open Pass126 Pass127 Pass128 Pass129 Pass133 Pass138 Pass139 Pass140
noncomputable section
set_option maxHeartbeats 5000000

def sweepBudget (n : ℕ) : ℝ :=
  Nat.rec 1 (fun _ b => 15+390*b) n

private theorem upper_budget_succ (n : ℕ) :
    sweepBudget (n+1) = 15+390*sweepBudget n := rfl

private theorem upper_budget_nonneg (n : ℕ) : 0 ≤ sweepBudget n := by
  induction n with
  | zero => norm_num [sweepBudget]
  | succ n ih => rw [upper_budget_succ]; positivity

private theorem full_chain_norm_le {z : ℝ} (hz : 1 < z) {i a : ℕ} (hi : 32 ≤ i) (ha : i ≤ a)
    (ha₅ : 5 ≤ blockCut z i a) (anchor : Finset ℕ → ℚ) (U : ℝ → ℕ → Finset ℕ → ℚ)
    {A B C M : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hanchor : fullNorm (blockCut z i a) anchor ≤ A*sweepScale z i)
    (hmass : primeBinMass (blockCut z i a) z ≤ M)
    (hV : ∀ p ∈ primeBin (blockCut z i a) z, sieveV p ≤ C*sieveV z)
    (hchild : ∀ b, i ≤ b → b < a → ∀ p ∈ primeBin (blockCut z i (b+1)) (blockCut z i b),
      fullNorm p (U p (b-32)) ≤ B*sweepScale p (b-32)) :
    fullNorm z (primeChain (blockCut z i a) z anchor (lowerChild U z i)) ≤
      (A+B*C*M)*sweepScale z i := by
  let cut := blockCut z i a
  have hcut := blockCut_le_root hz.le (by omega : 0 < i) ha
  rw [full_primeChain_norm ha₅ hcut]
  have hpoint : ∀ p ∈ primeBin cut z,
      fullNorm p (lowerChild U z i p) ≤ (B*C*sweepScale z i)/(p:ℝ) := by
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
    have hm := mul_le_mul_of_nonneg_left hval (div_nonneg hB (by norm_num : (0:ℝ) ≤ 10^24))
    unfold sweepScale
    convert hm using 1 <;> ring
  have hs : (∑ p ∈ primeBin cut z,2*fullNorm p (lowerChild U z i p)) ≤ (B*C*sweepScale z i)*M := calc
    _ ≤ ∑ p ∈ primeBin cut z,2*((B*C*sweepScale z i)/(p:ℝ)) :=
      Finset.sum_le_sum (fun p hp => mul_le_mul_of_nonneg_left (hpoint p hp) (by norm_num))
    _ = (B*C*sweepScale z i)*primeBinMass cut z := by
      rw [primeBinMass,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmass (mul_nonneg (mul_nonneg hB hC) (sweepScale_nonneg hz _))
  calc
    _ ≤ A*sweepScale z i+(B*C*sweepScale z i)*M := add_le_add hanchor hs
    _ = _ := by ring

private theorem lower_norm {n : ℕ} (hn : n < 4)
    (hU : ∀ {z : ℝ} {i : ℕ}, 1 < z → UpperHeightReady z i n → 257 ≤ i → i ≤ 975 →
      fullNorm z (extendedUpper n z i) ≤ sweepBudget n*sweepScale z i)
    {z : ℝ} {i : ℕ} (hz : 1 < z) (hlog : LowerHeightReady z i n) (hi : 289 ≤ i) (ht : i ≤ 1008) :
    fullNorm z (lowerWith (extendedUpper n) z i) ≤ (1+39*sweepBudget n)*sweepScale z i := by
  let a := blockCut z i 1008
  have hbig : Real.exp 600000+1 ≤ a := lower_block_high hz hn hi ht hlog
  have ha : 19 ≤ a := by linarith [Real.add_one_le_exp (600000:ℝ)]
  have hslab := lower_slab_bounds hz hi ht hbig
  rw [lowerWith,dif_pos (show 19 ≤ blockCut z i 1008 from ha)]
  have h := full_chain_norm_le hz (show 32 ≤ i by omega) ht (show 5 ≤ a by linarith)
    (terminalLower a ha).weights (extendedUpper n) (B:=sweepBudget n) (C:=13) (M:=3) (A:=1)
    (upper_budget_nonneg n) (by norm_num)
    (by simpa using lower_anchor_norm hz hi ht hbig ha) hslab.1
    (fun p hp => hslab.2 (mem_primeBin.mp hp).2.1 (mem_primeBin.mp hp).2.2.le)
    (fun b hb hbt p hp => by
      have hp₁ : (1:ℝ) < p := by exact_mod_cast (mem_primeBin.mp hp).1.one_lt
      exact hU hp₁ (lower_height_branch hz hn hi hb hbt hp hlog) (by omega) (by omega))
  convert h using 1
  ring

private theorem candidate_norm {n : ℕ} (hn : n < 4)
    (hU : ∀ {z : ℝ} {i : ℕ}, 1 < z → UpperHeightReady z i n → 257 ≤ i → i ≤ 975 →
      fullNorm z (extendedUpper n z i) ≤ sweepBudget n*sweepScale z i)
    {z : ℝ} {i : ℕ} (hz : 1 < z) (hlog : CandidateHeightReady z i n) (hi : 321 ≤ i) (ht : i ≤ 688) :
    fullNorm z (upperCandidate (extendedUpper n) z i) ≤ sweepBudget (n+1)*sweepScale z i := by
  let a := blockCut z i 688
  have hbig : Real.exp 600000+1 ≤ a := candidate_block_high hz hn hi ht hlog
  have ha : 5 ≤ a := by linarith [Real.add_one_le_exp (600000:ℝ)]
  have hslab := upper_slab_bounds hz hi ht hbig
  have h := full_chain_norm_le hz (show 32 ≤ i by omega) ht ha
    (upperSweepAnchor z i) (lowerWith (extendedUpper n)) (B:=1+39*sweepBudget n) (C:=5) (M:=2) (A:=5)
    (by linarith only [upper_budget_nonneg n]) (by norm_num)
    (upper_anchor_norm hz hi ht hbig) hslab.1
    (fun p hp => hslab.2 (mem_primeBin.mp hp).2.1 (mem_primeBin.mp hp).2.2.le)
    (fun b hb hbt p hp => by
      have hp₁ : (1:ℝ) < p := by exact_mod_cast (mem_primeBin.mp hp).1.one_lt
      exact lower_norm hn hU hp₁ (candidate_height_branch hz hn hi hb hbt hp hlog) (by omega) (by omega))
  unfold upperCandidate
  rw [upper_budget_succ]
  convert h using 1
  ring

theorem extended_upper_norm {n : ℕ} (hn : n ≤ 4) {z : ℝ} {i : ℕ} (hz : 1 < z)
    (hlog : UpperHeightReady z i n) (hi : 257 ≤ i) (ht : i ≤ 975) :
    fullNorm z (extendedUpper n z i) ≤ sweepBudget n*sweepScale z i := by
  induction n generalizing z i with
  | zero =>
    rw [show sweepBudget 0 = (1:ℝ) by rfl,one_mul]
    have hl : 600001 ≤ Real.log z := hlog
    exact seed_norm_le hz (by linarith only [hl]) (by omega)
  | succ n ih =>
    by_cases hc : 321 ≤ i ∧ i ≤ 688 ∧ candidateExcess n i ≤ iterExcess n i
    · simp only [extendedUpper_succ,if_pos hc]
      exact candidate_norm (by omega) (fun hz hr hi ht => ih (by omega) hz hr hi ht)
        hz (selected_height_ready hc hlog) hc.1 hc.2.1
    · simp only [extendedUpper_succ,if_neg hc]
      apply (ih (by omega) hz (carried_height_ready hc hlog) hi ht).trans
      apply mul_le_mul_of_nonneg_right _ (sweepScale_nonneg hz _)
      rw [upper_budget_succ]
      linarith only [upper_budget_nonneg n]

end
end TwinJacobsthal.Pass142

import TwinJacobsthal.Pass142HeightData
import TwinJacobsthal.Pass140Height

namespace TwinJacobsthal.Pass142
open Pass126 Pass128 Pass139
noncomputable section

def UpperHeightReady (z : ℝ) (i n : ℕ) : Prop := (upperHeight n i:ℝ) ≤ Real.log z
def LowerHeightReady (z : ℝ) (i n : ℕ) : Prop := (lowerHeight n i:ℝ) ≤ Real.log z
def CandidateHeightReady (z : ℝ) (i n : ℕ) : Prop := (candidateHeight n i:ℝ) ≤ Real.log z

theorem lower_block_high {z : ℝ} {n i : ℕ} (hz : 1 < z) (hn : n < 4) (hi : 289 ≤ i) (ht : i ≤ 1008)
    (hr : LowerHeightReady z i n) : Real.exp 600000+1 ≤ blockCut z i 1008 := by
  apply blockCut_high hz (by decide)
  have h : (600001:ℝ)*1008 ≤ (i:ℝ)*(lowerHeight n i:ℝ) := by exact_mod_cast lower_height_anchor hn hi ht
  exact h.trans (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _))

theorem candidate_block_high {z : ℝ} {n i : ℕ} (hz : 1 < z) (hn : n < 4) (hi : 321 ≤ i) (ht : i ≤ 688)
    (hr : CandidateHeightReady z i n) : Real.exp 600000+1 ≤ blockCut z i 688 := by
  apply blockCut_high hz (by decide)
  have h : (600001:ℝ)*688 ≤ (i:ℝ)*(candidateHeight n i:ℝ) := by exact_mod_cast candidate_height_anchor hn hi ht
  exact h.trans (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _))

private theorem transfer_branch_height {z : ℝ} {i b p t s : ℕ} (hz : 1 < z) (hi : 0 < i)
    (hb : 0 < b) (hp : p ∈ primeBin (blockCut z i (b+1)) (blockCut z i b))
    (hm : (b+1)*t ≤ i*s) (hl : (s:ℝ) ≤ Real.log z) : (t:ℝ) ≤ Real.log (p:ℝ) := by
  have h₁ : ((b:ℝ)+1)*(t:ℝ) ≤ (i:ℝ)*(s:ℝ) := by exact_mod_cast hm
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _))
  exact le_of_mul_le_mul_left (h₂.trans (block_branch_logs hz hi hb hp).1) (by positivity)

theorem lower_height_branch {z : ℝ} {n i b p : ℕ} (hz : 1 < z) (hn : n < 4)
    (hi : 289 ≤ i) (hb : i ≤ b) (ht : b < 1008)
    (hp : p ∈ primeBin (blockCut z i (b+1)) (blockCut z i b))
    (hr : LowerHeightReady z i n) : UpperHeightReady (p:ℝ) (b-32) n :=
  transfer_branch_height hz (by omega) (by omega) hp (lower_height_child hn hi hb ht) hr

theorem candidate_height_branch {z : ℝ} {n i b p : ℕ} (hz : 1 < z) (hn : n < 4)
    (hi : 321 ≤ i) (hb : i ≤ b) (ht : b < 688)
    (hp : p ∈ primeBin (blockCut z i (b+1)) (blockCut z i b))
    (hr : CandidateHeightReady z i n) : LowerHeightReady (p:ℝ) (b-32) n :=
  transfer_branch_height hz (by omega) (by omega) hp (candidate_height_child hn hi hb ht) hr

theorem selected_height_ready {z : ℝ} {i n : ℕ}
    (h : 321 ≤ i ∧ i ≤ 688 ∧ candidateExcess n i ≤ iterExcess n i)
    (hr : UpperHeightReady z i (n+1)) : CandidateHeightReady z i n := by
  simpa only [UpperHeightReady,CandidateHeightReady,upperHeight_succ,if_pos h] using hr

theorem carried_height_ready {z : ℝ} {i n : ℕ}
    (h : ¬ (321 ≤ i ∧ i ≤ 688 ∧ candidateExcess n i ≤ iterExcess n i))
    (hr : UpperHeightReady z i (n+1)) : UpperHeightReady z i n := by
  simpa only [UpperHeightReady,upperHeight_succ,if_neg h] using hr

end
end TwinJacobsthal.Pass142

import TwinJacobsthal.Pass153HighSeed

namespace TwinJacobsthal.Pass153
open Pass139 Pass146 Pass149 Pass150 Pass152 Pass102.DPMesh
set_option maxHeartbeats 32000000
set_option maxRecDepth 38000

def highAnchorGrid (j : ℕ) : Prop := 10982 ≤ j ∧ j < 10987

noncomputable def highAnchorExcess (j : ℕ) : ℕ :=
  roundUp (fractionCost (fun b => weightedPlan13.lowerBound 12 (b-32))
    j (j/32) 688 (highSeedCost 688)) (j^2)

private noncomputable def check (j : ℕ) : Bool :=
  decide (D+highAnchorExcess j ≤ upper j ∧ (j+1025)*fractionalHeight j ≤ 4374*6834000)

private theorem row_checks : (List.range 5).all (fun k => check (10982+k)) = true := by
  decide +kernel

theorem high_anchor_grid_row {j : ℕ} (hj : highAnchorGrid j) :
    D+highAnchorExcess j ≤ upper j ∧ (j+1025)*fractionalHeight j ≤ 4374*6834000 := by
  have he : 10982+(j-10982)=j := by unfold highAnchorGrid at hj; omega
  simpa only [he,check,decide_eq_true_eq] using List.all_eq_true.mp row_checks
    (j-10982) (List.mem_range.mpr (by unfold highAnchorGrid at hj; omega))

theorem anchor_block_343 :
    600001*688 ≤ 343*plan.candidateHeight 12 343 ∧
      plan.Select 12 343 (plan.upperData 12 343).1 ∧ weightedPlan13.bound 13 343 ≤ 10^7 := by
  decide +kernel

end TwinJacobsthal.Pass153

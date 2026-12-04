import TwinJacobsthal.Pass157MeshCost

namespace TwinJacobsthal.Pass157
open Pass139 Pass146 Pass149 Pass154
noncomputable section

/-- Quartered costs for the inherited sweep schedule and height certificate. -/
structure QuarterCosts where
  lowerCell : ℕ → ℕ → ℕ × ℕ
  upperCell : ℕ → ℕ → ℕ × ℕ
  selected : ℕ → ℕ → ℕ

def QuarterCosts.bound (Q : QuarterCosts) (H : RefinedSchedule) (n b : ℕ) : ℕ :=
  if n ≠ 0 ∧ 129 ≤ b ∧ b ≤ 688 then Q.selected (n-1) b
  else seedBound (H.highLeaf b) b

def QuarterCosts.lowerErrors (Q : QuarterCosts) (H : RefinedSchedule) (n b : ℕ) : ℕ :=
  Q.bound H n (b-32)

def QuarterCosts.lowerBound (Q : QuarterCosts) (H : RefinedSchedule) (n b : ℕ) : ℕ :=
  roundUp (weightedCost (refinedErrors (Q.lowerErrors H n)) (4*b) (4*1008) 5061
    (Q.lowerCell n b)) ((128*b)^2)

def QuarterCosts.upperErrors (Q : QuarterCosts) (H : RefinedSchedule) (n b : ℕ) : ℕ :=
  Q.lowerBound H n (b-32)

def QuarterCosts.candidateBound (Q : QuarterCosts) (H : RefinedSchedule) (n b : ℕ) : ℕ :=
  roundUp (weightedCost (refinedErrors (Q.upperErrors H n)) (4*b) (4*688) (H.anchorBound n b)
    (Q.upperCell n b)) ((128*b)^2)

structure QuarterCosts.Certified (Q : QuarterCosts) (H : RefinedSchedule)
    (S : SweepSchedule) (depth : ℕ) : Prop where
  lowerEnd : ∀ n < depth, Q.lowerCell n 1008 = (0,0)
  upperEnd : ∀ n < depth, Q.upperCell n 688 = (0,0)
  lowerStep : ∀ n < depth, ∀ b, 97 ≤ b → b < 1008 →
    Q.lowerCell n b = refinedCellStep (Q.lowerErrors H n) 1008 b (Q.lowerCell n (b+1))
  upperStep : ∀ n < depth, ∀ b, 129 ≤ b → b < 688 →
    Q.upperCell n b = refinedCellStep (Q.upperErrors H n) 688 b (Q.upperCell n (b+1))
  selectedStep : ∀ n < depth, ∀ b, 129 ≤ b → b ≤ 688 →
    Q.bound H (n+1) b =
      if S.Select n b (S.upperData n b).1 then Q.candidateBound H n b else Q.bound H n b

theorem bound_succ {Q : QuarterCosts} {H : RefinedSchedule} {S : SweepSchedule} {depth n b : ℕ}
    (HQ : Q.Certified H S depth) (hn : n < depth) :
    Q.bound H (n+1) b =
      if S.Select n b (S.upperData n b).1 then Q.candidateBound H n b else Q.bound H n b := by
  by_cases hb : 129 ≤ b ∧ b ≤ 688
  · exact HQ.selectedStep n hn b hb.1 hb.2
  · have hout (k : ℕ) : ¬ (k ≠ 0 ∧ 129 ≤ b ∧ b ≤ 688) := fun h => hb h.2
    have hsel : ¬S.Select n b (S.upperData n b).1 := fun h => hb ⟨h.1,h.2.1⟩
    simp only [QuarterCosts.bound,if_neg (hout n),if_neg (hout (n+1)),if_neg hsel]

theorem lower_cost {Q : QuarterCosts} {H : RefinedSchedule} {S : SweepSchedule} {depth n b : ℕ}
    (HQ : Q.Certified H S depth) (hn : n < depth) (hb : 97 ≤ b) (ht : b ≤ 1008) :
    abelChainCost (refinedErrors (Q.lowerErrors H n)) (4*b) (4*1008) 5061 ≤
      Q.lowerBound H n b*(32*(4*b))^2 := by
  unfold QuarterCosts.lowerBound
  rw [refined_abel_eq ht (HQ.lowerEnd n hn)
    (fun j hj hj' => HQ.lowerStep n hn j (hb.trans hj) hj')]
  rw [show 32*(4*b)=128*b by omega]
  exact le_roundUp_mul _ (by positivity)

theorem upper_cost {Q : QuarterCosts} {H : RefinedSchedule} {S : SweepSchedule} {depth n b : ℕ}
    (HQ : Q.Certified H S depth) (hn : n < depth) (hb : 129 ≤ b) (ht : b ≤ 688) :
    abelChainCost (refinedErrors (Q.upperErrors H n)) (4*b) (4*688) (H.anchorBound n b) ≤
      Q.candidateBound H n b*(32*(4*b))^2 := by
  unfold QuarterCosts.candidateBound
  rw [refined_abel_eq ht (HQ.upperEnd n hn)
    (fun j hj hj' => HQ.upperStep n hn j (hb.trans hj) hj')]
  rw [show 32*(4*b)=128*b by omega]
  exact le_roundUp_mul _ (by positivity)

end
end TwinJacobsthal.Pass157

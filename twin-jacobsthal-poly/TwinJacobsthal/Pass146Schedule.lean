import TwinJacobsthal.Pass146Seed
import TwinJacobsthal.Pass146Transfer

namespace TwinJacobsthal.Pass146
open Pass139 Pass138 Pass142
noncomputable section

/-- The natural-number suffix cost and the required log height times the block. -/
structure SweepSchedule where
  start : ℕ
  cap : ℕ → ℕ
  lowerCell : ℕ → ℕ → ℕ × ℕ
  upperCell : ℕ → ℕ → ℕ × ℕ
  selected : ℕ → ℕ → ℕ × ℕ

def SweepSchedule.lowerDeficit (S : SweepSchedule) (n b : ℕ) : ℕ :=
  roundUp (sweepAnchorMass 1008 80000+(S.lowerCell n b).1) ((32*b)^2)

def SweepSchedule.lowerHeight (S : SweepSchedule) (n b : ℕ) : ℕ :=
  roundUp (S.lowerCell n b).2 b

def SweepSchedule.candidateExcess (S : SweepSchedule) (n b : ℕ) : ℕ :=
  roundUp (sweepAnchorMass 688 (seedExcess 688)+(S.upperCell n b).1) ((32*b)^2)

def SweepSchedule.candidateHeight (S : SweepSchedule) (n b : ℕ) : ℕ :=
  roundUp (S.upperCell n b).2 b

def SweepSchedule.Select (S : SweepSchedule) (n b prior : ℕ) : Prop :=
  129 ≤ b ∧ b ≤ 688 ∧ S.start ≤ b ∧
  S.candidateExcess n b ≤ prior ∧ b*S.candidateHeight n b ≤ S.cap n*10^6

instance (S : SweepSchedule) (n b prior : ℕ) : Decidable (S.Select n b prior) := by
  unfold SweepSchedule.Select
  infer_instance

/-- Cached cost and required height. Entries outside the selected range use the leaf. -/
def SweepSchedule.upperData (S : SweepSchedule) (n b : ℕ) : ℕ × ℕ :=
  if n ≠ 0 ∧ 129 ≤ b ∧ b ≤ 688 then S.selected (n-1) b
  else (seedExcess b, 30001)

structure SweepSchedule.Certified (S : SweepSchedule) (depth : ℕ) : Prop where
  lowerEnd : ∀ n < depth, S.lowerCell n 1008 = (0,30001*1008)
  upperEnd : ∀ n < depth, S.upperCell n 688 = (0,30001*688)
  lowerStep : ∀ n < depth, ∀ b, 97 ≤ b → b < 1008 →
    S.lowerCell n b = ((S.lowerCell n (b+1)).1 + sweepBlockMass b*(S.upperData n (b-32)).1,
      max (S.lowerCell n (b+1)).2 ((b+1)*(S.upperData n (b-32)).2))
  upperStep : ∀ n < depth, ∀ b, 129 ≤ b → b < 688 →
    S.upperCell n b = ((S.upperCell n (b+1)).1 + sweepBlockMass b*S.lowerDeficit n (b-32),
      max (S.upperCell n (b+1)).2 ((b+1)*S.lowerHeight n (b-32)))

  selectedStep : ∀ n < depth, ∀ b, 129 ≤ b → b ≤ 688 →
    S.upperData (n+1) b =
      if S.Select n b (S.upperData n b).1 then (S.candidateExcess n b, S.candidateHeight n b)
      else S.upperData n b

theorem upperData_succ {S : SweepSchedule} {depth n i : ℕ}
    (H : S.Certified depth) (hn : n < depth) :
    S.upperData (n+1) i =
      if S.Select n i (S.upperData n i).1 then (S.candidateExcess n i, S.candidateHeight n i)
      else S.upperData n i := by
  by_cases hi : 129 ≤ i ∧ i ≤ 688
  · exact H.selectedStep n hn i hi.1 hi.2
  · have hsel : ¬ S.Select n i (seedExcess i) := fun h => hi ⟨h.1,h.2.1⟩
    have hout (k : ℕ) : ¬ (k ≠ 0 ∧ 129 ≤ i ∧ i ≤ 688) := fun h => hi h.2
    simp only [hsel,if_false,SweepSchedule.upperData,if_neg (hout n),if_neg (hout (n+1))]

private theorem suffix_sum {a b : ℕ} (hab : a ≤ b) (f total : ℕ → ℕ)
    (hb : total b=0) (hstep : ∀ j, a ≤ j → j < b → total j=total (j+1)+f j) :
    (∑ k ∈ Finset.range (b-a), f (a+k)) = total a := by
  have he : ∀ n ≤ b-a, total a=total (a+n)+∑ k ∈ Finset.range n,f (a+k) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih (by omega : n ≤ b-a),
        hstep (a+n) (by omega) (by omega : a+n < b)]
      simp only [Nat.add_assoc]
      omega
  have hf := he (b-a) le_rfl
  rw [Nat.add_sub_of_le hab,hb,zero_add] at hf
  exact hf.symm

theorem lower_cost {S : SweepSchedule} {depth n b : ℕ} (H : S.Certified depth)
    (hn : n < depth) (hb : 97 ≤ b) (ht : b ≤ 1008) :
    sweepAnchorMass 1008 80000 +
      ∑ k ∈ Finset.range (1008-b), sweepBlockMass (b+k)*(S.upperData n (b+k-32)).1 ≤
      S.lowerDeficit n b*(32*b)^2 := by
  rw [suffix_sum ht (fun j => sweepBlockMass j*(S.upperData n (j-32)).1)
    (fun j => (S.lowerCell n j).1) (congrArg Prod.fst (H.lowerEnd n hn))
    (fun j hj hq => congrArg Prod.fst (H.lowerStep n hn j (hb.trans hj) hq))]
  exact le_roundUp_mul _ (by positivity)

theorem candidate_cost {S : SweepSchedule} {depth n b : ℕ} (H : S.Certified depth)
    (hn : n < depth) (hb : 129 ≤ b) (ht : b ≤ 688) :
    sweepAnchorMass 688 (seedExcess 688) +
      ∑ k ∈ Finset.range (688-b), sweepBlockMass (b+k)*S.lowerDeficit n (b+k-32) ≤
      S.candidateExcess n b*(32*b)^2 := by
  rw [suffix_sum ht (fun j => sweepBlockMass j*S.lowerDeficit n (j-32))
    (fun j => (S.upperCell n j).1) (congrArg Prod.fst (H.upperEnd n hn))
    (fun j hj hq => congrArg Prod.fst (H.upperStep n hn j (hb.trans hj) hq))]
  exact le_roundUp_mul _ (by positivity)

private theorem suffix_max {i a b : ℕ} (hi : i ≤ b) (hb : b ≤ a)
    (v t : ℕ → ℕ) (hstep : ∀ k, i ≤ k → k < a → t k = max (t (k+1)) (v k)) :
    t b ≤ t i := by
  induction b,hi using Nat.le_induction with
  | base => exact le_rfl
  | succ b hbi ih =>
    have h := hstep b hbi (by omega)
    exact ((le_max_left _ _).trans_eq h.symm).trans (ih (by omega))

theorem lower_height_anchor {S : SweepSchedule} {depth n i : ℕ} (H : S.Certified depth)
    (hn : n < depth) (hi : 97 ≤ i) (ht : i ≤ 1008) :
    30001*1008 ≤ i*S.lowerHeight n i := by
  have h := suffix_max ht le_rfl (fun b => (b+1)*(S.upperData n (b-32)).2)
    (fun b => (S.lowerCell n b).2)
    (fun b hb hbt => congrArg Prod.snd (H.lowerStep n hn b (hi.trans hb) hbt))
  dsimp only at h
  rw [H.lowerEnd n hn] at h
  exact le_trans h (by
    simpa only [SweepSchedule.lowerHeight,Nat.mul_comm] using
      le_roundUp_mul (S.lowerCell n i).2 (show 0 < i by omega))

theorem candidate_height_anchor {S : SweepSchedule} {depth n i : ℕ} (H : S.Certified depth)
    (hn : n < depth) (hi : 129 ≤ i) (ht : i ≤ 688) :
    30001*688 ≤ i*S.candidateHeight n i := by
  have h := suffix_max ht le_rfl (fun b => (b+1)*S.lowerHeight n (b-32))
    (fun b => (S.upperCell n b).2)
    (fun b hb hbt => congrArg Prod.snd (H.upperStep n hn b (hi.trans hb) hbt))
  dsimp only at h
  rw [H.upperEnd n hn] at h
  exact le_trans h (by
    simpa only [SweepSchedule.candidateHeight,Nat.mul_comm] using
      le_roundUp_mul (S.upperCell n i).2 (show 0 < i by omega))

theorem lower_height_child {S : SweepSchedule} {depth n i b : ℕ} (H : S.Certified depth)
    (hn : n < depth) (hi : 97 ≤ i) (hb : i ≤ b) (ht : b < 1008) :
    (b+1)*(S.upperData n (b-32)).2 ≤ i*S.lowerHeight n i := by
  have h := suffix_max hb ht.le (fun b => (b+1)*(S.upperData n (b-32)).2)
    (fun b => (S.lowerCell n b).2)
    (fun b hb hbt => congrArg Prod.snd (H.lowerStep n hn b (hi.trans hb) hbt))
  have hs := congrArg Prod.snd (H.lowerStep n hn b (hi.trans hb) ht)
  exact ((le_max_right _ _).trans_eq hs.symm).trans (h.trans
    (by simpa only [SweepSchedule.lowerHeight,Nat.mul_comm] using
      le_roundUp_mul (S.lowerCell n i).2 (show 0 < i by omega)))

theorem candidate_height_child {S : SweepSchedule} {depth n i b : ℕ} (H : S.Certified depth)
    (hn : n < depth) (hi : 129 ≤ i) (hb : i ≤ b) (ht : b < 688) :
    (b+1)*S.lowerHeight n (b-32) ≤ i*S.candidateHeight n i := by
  have h := suffix_max hb ht.le (fun b => (b+1)*S.lowerHeight n (b-32))
    (fun b => (S.upperCell n b).2)
    (fun b hb hbt => congrArg Prod.snd (H.upperStep n hn b (hi.trans hb) hbt))
  have hs := congrArg Prod.snd (H.upperStep n hn b (hi.trans hb) ht)
  exact ((le_max_right _ _).trans_eq hs.symm).trans (h.trans
    (by simpa only [SweepSchedule.candidateHeight,Nat.mul_comm] using
      le_roundUp_mul (S.upperCell n i).2 (show 0 < i by omega)))

end
end TwinJacobsthal.Pass146

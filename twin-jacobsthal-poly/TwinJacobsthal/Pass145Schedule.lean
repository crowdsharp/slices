import TwinJacobsthal.Pass145Seed
import TwinJacobsthal.Pass144MediumTransfer

namespace TwinJacobsthal.Pass145
open Pass139 Pass138 Pass142 Pass144
noncomputable section

/-- The natural-number suffix cost and the required log height times the block. -/
structure SweepSchedule where
  start : ℕ
  cap : ℕ → ℕ
  lowerCell : ℕ → ℕ → ℕ × ℕ
  upperCell : ℕ → ℕ → ℕ × ℕ

def SweepSchedule.lowerDeficit (S : SweepSchedule) (n b : ℕ) : ℕ :=
  roundUp (mediumAnchorMass 1008 80000+(S.lowerCell n b).1) ((32*b)^2)

def SweepSchedule.lowerHeight (S : SweepSchedule) (n b : ℕ) : ℕ :=
  roundUp (S.lowerCell n b).2 b

def SweepSchedule.candidateExcess (S : SweepSchedule) (n b : ℕ) : ℕ :=
  roundUp (mediumAnchorMass 688 (seedExcess 688)+(S.upperCell n b).1) ((32*b)^2)

def SweepSchedule.candidateHeight (S : SweepSchedule) (n b : ℕ) : ℕ :=
  roundUp (S.upperCell n b).2 b

def SweepSchedule.Select (S : SweepSchedule) (n b prior : ℕ) : Prop :=
  225 ≤ b ∧ b ≤ 688 ∧ S.start ≤ b ∧
  S.candidateExcess n b ≤ prior ∧ b*S.candidateHeight n b ≤ S.cap n*10^6

instance (S : SweepSchedule) (n b prior : ℕ) : Decidable (S.Select n b prior) := by
  unfold SweepSchedule.Select
  infer_instance

def SweepSchedule.upperData (S : SweepSchedule) (n : ℕ) : ℕ → ℕ × ℕ :=
  Nat.rec (fun b => (seedExcess b, 208001))
    (fun k old b =>
      if S.Select k b (old b).1 then (S.candidateExcess k b, S.candidateHeight k b)
      else old b) n

structure SweepSchedule.Certified (S : SweepSchedule) (depth : ℕ) : Prop where
  lowerEnd : ∀ n < depth, S.lowerCell n 1008 = (0,208001*1008)
  upperEnd : ∀ n < depth, S.upperCell n 688 = (0,208001*688)
  lowerStep : ∀ n < depth, ∀ b, 193 ≤ b → b < 1008 →
    S.lowerCell n b = ((S.lowerCell n (b+1)).1 + mediumBlockMass b*(S.upperData n (b-32)).1,
      max (S.lowerCell n (b+1)).2 ((b+1)*(S.upperData n (b-32)).2))
  upperStep : ∀ n < depth, ∀ b, 225 ≤ b → b < 688 →
    S.upperCell n b = ((S.upperCell n (b+1)).1 + mediumBlockMass b*S.lowerDeficit n (b-32),
      max (S.upperCell n (b+1)).2 ((b+1)*S.lowerHeight n (b-32)))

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
    (hn : n < depth) (hb : 193 ≤ b) (ht : b ≤ 1008) :
    mediumAnchorMass 1008 80000 +
      ∑ k ∈ Finset.range (1008-b), mediumBlockMass (b+k)*(S.upperData n (b+k-32)).1 ≤
      S.lowerDeficit n b*(32*b)^2 := by
  rw [suffix_sum ht (fun j => mediumBlockMass j*(S.upperData n (j-32)).1)
    (fun j => (S.lowerCell n j).1) (congrArg Prod.fst (H.lowerEnd n hn))
    (fun j hj hq => congrArg Prod.fst (H.lowerStep n hn j (hb.trans hj) hq))]
  exact le_roundUp_mul _ (by positivity)

theorem candidate_cost {S : SweepSchedule} {depth n b : ℕ} (H : S.Certified depth)
    (hn : n < depth) (hb : 225 ≤ b) (ht : b ≤ 688) :
    mediumAnchorMass 688 (seedExcess 688) +
      ∑ k ∈ Finset.range (688-b), mediumBlockMass (b+k)*S.lowerDeficit n (b+k-32) ≤
      S.candidateExcess n b*(32*b)^2 := by
  rw [suffix_sum ht (fun j => mediumBlockMass j*S.lowerDeficit n (j-32))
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
    (hn : n < depth) (hi : 193 ≤ i) (ht : i ≤ 1008) :
    208001*1008 ≤ i*S.lowerHeight n i := by
  have h := suffix_max ht le_rfl (fun b => (b+1)*(S.upperData n (b-32)).2)
    (fun b => (S.lowerCell n b).2)
    (fun b hb hbt => congrArg Prod.snd (H.lowerStep n hn b (hi.trans hb) hbt))
  dsimp only at h
  rw [H.lowerEnd n hn] at h
  exact le_trans h (by
    simpa only [SweepSchedule.lowerHeight,Nat.mul_comm] using
      le_roundUp_mul (S.lowerCell n i).2 (show 0 < i by omega))

theorem candidate_height_anchor {S : SweepSchedule} {depth n i : ℕ} (H : S.Certified depth)
    (hn : n < depth) (hi : 225 ≤ i) (ht : i ≤ 688) :
    208001*688 ≤ i*S.candidateHeight n i := by
  have h := suffix_max ht le_rfl (fun b => (b+1)*S.lowerHeight n (b-32))
    (fun b => (S.upperCell n b).2)
    (fun b hb hbt => congrArg Prod.snd (H.upperStep n hn b (hi.trans hb) hbt))
  dsimp only at h
  rw [H.upperEnd n hn] at h
  exact le_trans h (by
    simpa only [SweepSchedule.candidateHeight,Nat.mul_comm] using
      le_roundUp_mul (S.upperCell n i).2 (show 0 < i by omega))

theorem lower_height_child {S : SweepSchedule} {depth n i b : ℕ} (H : S.Certified depth)
    (hn : n < depth) (hi : 193 ≤ i) (hb : i ≤ b) (ht : b < 1008) :
    (b+1)*(S.upperData n (b-32)).2 ≤ i*S.lowerHeight n i := by
  have h := suffix_max hb ht.le (fun b => (b+1)*(S.upperData n (b-32)).2)
    (fun b => (S.lowerCell n b).2)
    (fun b hb hbt => congrArg Prod.snd (H.lowerStep n hn b (hi.trans hb) hbt))
  have hs := congrArg Prod.snd (H.lowerStep n hn b (hi.trans hb) ht)
  exact ((le_max_right _ _).trans_eq hs.symm).trans (h.trans
    (by simpa only [SweepSchedule.lowerHeight,Nat.mul_comm] using
      le_roundUp_mul (S.lowerCell n i).2 (show 0 < i by omega)))

theorem candidate_height_child {S : SweepSchedule} {depth n i b : ℕ} (H : S.Certified depth)
    (hn : n < depth) (hi : 225 ≤ i) (hb : i ≤ b) (ht : b < 688) :
    (b+1)*S.lowerHeight n (b-32) ≤ i*S.candidateHeight n i := by
  have h := suffix_max hb ht.le (fun b => (b+1)*S.lowerHeight n (b-32))
    (fun b => (S.upperCell n b).2)
    (fun b hb hbt => congrArg Prod.snd (H.upperStep n hn b (hi.trans hb) hbt))
  have hs := congrArg Prod.snd (H.upperStep n hn b (hi.trans hb) ht)
  exact ((le_max_right _ _).trans_eq hs.symm).trans (h.trans
    (by simpa only [SweepSchedule.candidateHeight,Nat.mul_comm] using
      le_roundUp_mul (S.upperCell n i).2 (show 0 < i by omega)))

end
end TwinJacobsthal.Pass145

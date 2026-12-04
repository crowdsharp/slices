import TwinJacobsthal.Pass163ConcreteSchedule

namespace TwinJacobsthal.Pass163
open Pass162
set_option maxHeartbeats 4500000
set_option maxRecDepth 14000

/-- Record the fields needed to move a checked stage into the assembled schedule. -/
structure StageAgreement (T U : Schedule) (n : ℕ) : Prop where
  lowerCells : T.lowerCells n = U.lowerCells n
  upperCells : T.upperCells n = U.upperCells n
  lowerCost : T.lowerCost n = U.lowerCost n
  lowerHeight : T.lowerHeight n = U.lowerHeight n
  upperCost : T.upperCost n = U.upperCost n
  upperHeight : T.upperHeight n = U.upperHeight n
  nextRow : T.upperRow (n+1) = U.upperRow (n+1)
  selected : T.upperSelected n = U.upperSelected n

namespace StageAgreement
variable {T U : Schedule} {n : ℕ}

theorem lower_step (h : StageAgreement T U n) {t : ℕ}
    (hs : U.lowerCells n t = SuffixCell.prepend (fun k => 2*k)
      (U.lowerCost n) (U.lowerHeight n) t (U.lowerCells n (t+1))) :
    T.lowerCells n t = SuffixCell.prepend (fun k => 2*k)
      (T.lowerCost n) (T.lowerHeight n) t (T.lowerCells n (t+1)) := by
  rw [h.lowerCells,h.lowerCost,h.lowerHeight]
  exact hs

theorem upper_suffix (h : StageAgreement T U n)
    (hs : CheckedSuffix (fun k => 2*k) (U.upperCost n) (U.upperHeight n) 2745 11008 600001 (U.upperCells n)) :
    CheckedSuffix (fun k => 2*k) (T.upperCost n) (T.upperHeight n) 2745 11008 600001 (T.upperCells n) := by
  rw [h.upperCost,h.upperHeight,h.upperCells]
  exact hs

theorem carry (h : StageAgreement T U n) {t : ℕ}
    (hs : (U.upperRow (n+1) t).Encloses (U.upperSelected n t)) :
    (T.upperRow (n+1) t).Encloses (T.upperSelected n t) := by
  rw [h.nextRow,h.selected]
  exact hs

end StageAgreement

/-- Linking a stage reads only its four table references. Individual proof
blocks can be checked in a module with just the neighboring table inputs. -/
theorem candidate_slice_link {n : ℕ} {lo up prev next : Packed}
    (hl : lowerTable[n]?.getD emptyPacked = lo)
    (hu : upperTable[n]?.getD emptyPacked = up)
    (hp : n = 0 ∨ carryTable[n-1]?.getD emptyPacked = prev)
    (hn : carryTable[n]?.getD emptyPacked = next) :
    StageAgreement candidateSchedule (sliceSchedule n lo up prev next) n := by
  let U := sliceSchedule n lo up prev next
  have Hlower : candidateSchedule.lowerCells n = U.lowerCells n := by
    change (fun t => if 11520 ≤ t then sharedCell t else unpackCell (lowerTable[n]?.getD emptyPacked) (t-2187)) =
      (fun t => if 11520 ≤ t then sharedCell t else unpackCell lo (t-2187))
    rw [hl]
  have Hupper : candidateSchedule.upperCells n = U.upperCells n := by
    change (fun t => unpackCell (upperTable[n]?.getD emptyPacked) (t-2745)) =
      (fun t => unpackCell up (t-2745))
    rw [hu]
  have HdataNext : candidateSchedule.upperData (n+1) = U.upperData (n+1) := by
    change (fun t => unpackRow (carryTable[n+1-1]?.getD emptyPacked) (t-2745)) =
      (fun t => unpackRow (if n+1=n+1 then next else prev) (t-2745))
    rw [show n+1-1=n by omega,hn,if_pos rfl]
  have Hnext : candidateSchedule.upperRow (n+1) = U.upperRow (n+1) := by
    funext t
    unfold Schedule.upperRow
    rw [HdataNext]
    rfl
  have Hrow : candidateSchedule.upperRow n = U.upperRow n := by
    by_cases hzero : n=0
    · subst n
      funext t
      exact if_pos (Or.inl rfl) |>.trans (if_pos (Or.inl rfl)).symm
    · have hh := hp.resolve_left hzero
      have Hd : candidateSchedule.upperData n = U.upperData n := by
        change (fun t => unpackRow (carryTable[n-1]?.getD emptyPacked) (t-2745)) =
          (fun t => unpackRow (if n=n+1 then next else prev) (t-2745))
        rw [hh,if_neg (show ¬n=n+1 by omega)]
      funext t
      unfold Schedule.upperRow
      rw [Hd]
      rfl
  have Hflag : candidateSchedule.select n = U.select n := by
    change (fun t => unpackSelected (carryTable[n]?.getD emptyPacked) (t-2745)) =
      (fun t => unpackSelected next (t-2745))
    rw [hn]
  have Hselected : candidateSchedule.upperSelected n = U.upperSelected n := by
    funext t
    simp only [Schedule.upperSelected,Hflag,Hrow,Schedule.upperCandidate,Hupper]
  refine ⟨Hlower,Hupper,?_,?_,?_,?_,Hnext,Hselected⟩
  · funext t
    simp only [Schedule.lowerCost,Hrow]
    rfl
  · funext t
    simp only [Schedule.lowerHeight,Hrow]
    rfl
  · funext t
    simp only [Schedule.upperCost,Schedule.lowerRow,Hlower]
    rfl
  · funext t
    simp only [Schedule.upperHeight,Schedule.lowerRow,Hlower]
    rfl

end TwinJacobsthal.Pass163

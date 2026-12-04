import TwinJacobsthal.Pass178RankinLogBounds
import Mathlib.Tactic.IntervalCases

namespace TwinJacobsthal.Pass178
open Pass170
noncomputable section

def checkRankinSlice (check : RankinBox → Bool) (block : Array RankinBox) (j : ℕ) : Bool :=
  (List.range (min 8 (block.size-8*j))).all fun k => match block[8*j+k]? with
    | some box => check box | none => false

theorem rankin_rows_checked_by_slices (check : RankinBox → Bool) (block : Array RankinBox)
    (hsize : block.size ≤ 32) (hcheck : ∀ j < 4, checkRankinSlice check block j = true) :
    RankinRowsChecked check [block] := by
  apply rankin_rows_checked
  apply List.all_eq_true.mpr
  intro k hk
  have hk' := List.mem_range.mp hk
  let j := k/8
  have hj : j < 4 := by dsimp [j]; omega
  have ht : k%8 < min 8 (block.size-8*j) := by dsimp [j]; omega
  have h := List.all_eq_true.mp (hcheck j hj) (k%8) (List.mem_range.mpr ht)
  rw [show 8*j+k%8=k by dsimp [j]; omega] at h
  exact h

end
end TwinJacobsthal.Pass178

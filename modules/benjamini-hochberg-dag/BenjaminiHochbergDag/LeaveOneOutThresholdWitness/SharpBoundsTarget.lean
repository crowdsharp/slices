import BenjaminiHochbergDag.Specs
import Mathlib.Data.Finset.Lattice.Fold

open scoped Classical

namespace BenjaminiHochbergDag.LeaveOneOutThresholdWitness


theorem leave_one_out_threshold_ok : BenjaminiHochbergDag.Specs.LeaveOneOutThresholdWitnessSpec := by
  classical
  intro m _ α _ P i
  let P₀ := Function.update P i 0
  let k₀ := Specs.bhRejectCount α P₀
  dsimp only
  intro hk₁ hkm hcard hi
  change 1 ≤ k₀ at hk₁
  change k₀ ≤ m at hkm
  have hcard' : k₀ ≤ (Finset.univ.filter
      (fun j : Fin m => P j ≤ ((k₀ : ℝ) / (m : ℝ)) * α)).card := by
    apply hcard.trans (Finset.card_le_card ?_)
    intro j hj
    obtain ⟨_, hj⟩ := Finset.mem_filter.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    by_cases hji : j = i
    · simpa only [hji] using hi
    · simpa [P₀, Function.update_of_ne hji] using hj
  change k₀ ≤ Specs.bhRejectCount α P
  unfold Specs.bhRejectCount
  simpa only [ite_eq_left hcard'] using
    (Finset.le_sup (f := fun k : ℕ => if k ≤ (Finset.univ.filter
      (fun j : Fin m => P j ≤ ((k : ℝ) / (m : ℝ)) * α)).card then k else 0)
      (Finset.mem_Icc.mpr ⟨hk₁, hkm⟩))

end BenjaminiHochbergDag.LeaveOneOutThresholdWitness

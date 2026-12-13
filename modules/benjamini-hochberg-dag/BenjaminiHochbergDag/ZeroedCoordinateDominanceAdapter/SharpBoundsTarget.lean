import BenjaminiHochbergDag.Specs
import Mathlib.Data.Finset.Lattice.Fold

open scoped Classical

namespace BenjaminiHochbergDag.ZeroedCoordinateDominanceAdapter


theorem zeroed_coordinate_dominance_ok : BenjaminiHochbergDag.Specs.ZeroedCoordinateDominanceAdapterSpec := by
  classical
  intro m hm α hα P i
  let P₀ := Function.update P i 0
  have hbase : 1 ≤ (Finset.univ.filter
      (fun j : Fin m => P₀ j ≤ (((1 : ℕ) : ℝ) / (m : ℝ)) * α)).card := by
    apply Finset.card_pos.mpr
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa [P₀] using mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg m)) hα
  refine ⟨?_, ?_, ?_⟩
  · unfold Specs.bhRejectCount
    simpa only [ite_eq_left hbase] using
      (Finset.le_sup (f := fun k : ℕ => if k ≤ (Finset.univ.filter
        (fun j : Fin m => P₀ j ≤ ((k : ℝ) / (m : ℝ)) * α)).card then k else 0)
        (Finset.mem_Icc.mpr ⟨le_rfl, hm⟩))
  · unfold Specs.bhRejectCount
    apply Finset.sup_le
    intro k hk
    split
    · exact (Finset.mem_Icc.mp hk).2
    · exact Nat.zero_le _
  · unfold Specs.bhRejectCount
    apply Finset.sup_le
    intro k hk
    by_cases h : k ≤ (Finset.univ.filter
        (fun j : Fin m => P j ≤ ((k : ℝ) / (m : ℝ)) * α)).card
    · have h₀ : k ≤ (Finset.univ.filter
          (fun j : Fin m => P₀ j ≤ ((k : ℝ) / (m : ℝ)) * α)).card := by
        apply h.trans (Finset.card_le_card ?_)
        intro j hj
        obtain ⟨_, hj⟩ := Finset.mem_filter.mp hj
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_cases hji : j = i
        · subst j
          simpa [P₀] using mul_nonneg (div_nonneg (Nat.cast_nonneg k) (Nat.cast_nonneg m)) hα
        · simpa [P₀, Function.update_of_ne hji] using hj
      rw [ite_eq_left h]
      simpa only [ite_eq_left h₀] using
        (Finset.le_sup (f := fun k : ℕ => if k ≤ (Finset.univ.filter
          (fun j : Fin m => P₀ j ≤ ((k : ℝ) / (m : ℝ)) * α)).card then k else 0) hk)
    · rw [ite_eq_right h]
      exact Nat.zero_le _

end BenjaminiHochbergDag.ZeroedCoordinateDominanceAdapter

import KonigHallBipartiteDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open scoped Classical

namespace KonigHallBipartiteDag.BipartiteNeighborhoodDoubleCountAdapter


theorem bip_nbhd_double_count_ok : KonigHallBipartiteDag.Specs.BipartiteNeighborhoodDoubleCountAdapterSpec := by
  classical
  intro m n E _ S T
  let W (u : Fin m) (v : Fin n) : ℕ := if E u v then 1 else 0
  have row (u : Fin m) (hu : u ∈ S) :
      (Finset.univ.filter (E u)).card = ∑ v ∈ T, W u v := by
    calc
      _ = ∑ v : Fin n, W u v := by simp [W, ← Finset.sum_filter]
      _ = _ := (Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => by
        have h : ¬ E u v := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, h⟩)
        simp [W, h])).symm
  have col (v : Fin n) : (∑ u ∈ S, W u v) ≤ (Finset.univ.filter (fun u => E u v)).card := by
    calc
      _ ≤ ∑ u : Fin m, W u v := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = _ := by simp [W, ← Finset.sum_filter]
  calc
    _ = ∑ u ∈ S, ∑ v ∈ T, W u v := Finset.sum_congr rfl row
    _ = ∑ v ∈ T, ∑ u ∈ S, W u v := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum (fun v _ => col v)

end KonigHallBipartiteDag.BipartiteNeighborhoodDoubleCountAdapter

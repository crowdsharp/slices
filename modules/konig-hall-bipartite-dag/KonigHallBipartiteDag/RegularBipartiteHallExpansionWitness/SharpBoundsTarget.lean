import KonigHallBipartiteDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

open scoped Classical

namespace KonigHallBipartiteDag.RegularBipartiteHallExpansionWitness


theorem regular_hall_exp_ok : KonigHallBipartiteDag.Specs.RegularBipartiteHallExpansionWitnessSpec := by
  classical
  intro m n d E _ S hd hrow hcol
  let T := Finset.univ.filter (fun v : Fin n => ∃ u ∈ S, E u v)
  let W (u : Fin m) (v : Fin n) : ℕ := if E u v then 1 else 0
  have row (u : Fin m) (hu : u ∈ S) : (∑ v ∈ T, W u v) = d := by
    calc
      _ = ∑ v : Fin n, W u v := Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => by
        have h : ¬ E u v := fun h => hv (Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, hu, h⟩)
        simp [W, h])
      _ = _ := by
        dsimp only [W]
        rw [← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul, mul_one, hrow u]
  have col (v : Fin n) : (∑ u ∈ S, W u v) ≤ d := by
    calc
      _ ≤ ∑ u : Fin m, W u v := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = _ := by
        dsimp only [W]
        rw [← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul, mul_one, hcol v]
  apply Nat.le_of_mul_le_mul_right _ hd
  calc
    S.card * d = ∑ _u ∈ S, d := by simp [Nat.nsmul_eq_mul]
    _ = ∑ u ∈ S, ∑ v ∈ T, W u v := (Finset.sum_congr rfl row).symm
    _ = ∑ v ∈ T, ∑ u ∈ S, W u v := Finset.sum_comm
    _ ≤ ∑ _v ∈ T, d := Finset.sum_le_sum (fun v _ => col v)
    _ = T.card * d := by simp [Nat.nsmul_eq_mul]

end KonigHallBipartiteDag.RegularBipartiteHallExpansionWitness

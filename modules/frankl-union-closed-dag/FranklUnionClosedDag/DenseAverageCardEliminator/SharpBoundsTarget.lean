import FranklUnionClosedDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace FranklUnionClosedDag.DenseAverageCardEliminator


theorem dense_average_card_uc_ok : FranklUnionClosedDag.Specs.DenseAverageCardEliminatorSpec := by

  intro n fam hn h
  let occurs (x : Fin n) := (fam.filter (fun a => x ∈ a)).card
  have hsub (a : Finset (Fin n)) : (Finset.univ.filter (fun x => x ∈ a)) = a := by
    ext x
    simp
  have hSum : (∑ x : Fin n, occurs x) = ∑ a ∈ fam, a.card := by
    calc
      _ = ∑ x : Fin n, ∑ a ∈ fam, if x ∈ a then 1 else 0 := by
        simp only [occurs, Finset.sum_boole, Nat.cast_id]
      _ = ∑ a ∈ fam, ∑ x : Fin n, if x ∈ a then 1 else 0 := Finset.sum_comm
      _ = _ := by simp only [Finset.sum_boole, Nat.cast_id, hsub]
  by_contra hbad
  have hno (x : Fin n) : 2 * occurs x < fam.card :=
    Nat.lt_of_not_ge (fun hx => hbad ⟨x, hx⟩)
  have hlt : ∑ x : Fin n, 2 * occurs x < ∑ _x : Fin n, fam.card :=
    Finset.sum_lt_sum (fun x _ => (hno x).le) ⟨⟨0, by omega⟩, Finset.mem_univ _, hno _⟩
  rw [← Finset.mul_sum, hSum] at hlt
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at hlt
  exact hlt.not_ge h


end FranklUnionClosedDag.DenseAverageCardEliminator

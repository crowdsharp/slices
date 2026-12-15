import CollatzWielandtPerronDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace CollatzWielandtPerronDag.CollatzWielandtMinRatioLowerWitness


theorem cw_min_ratio_lower_ok : CollatzWielandtPerronDag.Specs.CollatzWielandtMinRatioLowerWitnessSpec := by
  intro n A u x ρ hn hpos hleft
  by_contra! h
  have hsum : (∑ i : Fin n, u i * (ρ * x i)) <
      ∑ i : Fin n, u i * (∑ j : Fin n, A i j * x j) :=
    Finset.sum_lt_sum_of_nonempty ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun i _ => mul_lt_mul_of_pos_left ((lt_div_iff₀ (hpos i).2).mp (h i)) (hpos i).1)
  have he : (∑ i : Fin n, u i * (∑ j : Fin n, A i j * x j)) =
      ∑ j : Fin n, u j * (ρ * x j) := calc
    _ = ∑ i : Fin n, ∑ j : Fin n, (u i * A i j) * x j := by
      simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ j : Fin n, (∑ i : Fin n, u i * A i j) * x j := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := Finset.sum_congr rfl fun j _ => by rw [hleft]; ac_rfl
  exact (ne_of_lt hsum) he.symm

end CollatzWielandtPerronDag.CollatzWielandtMinRatioLowerWitness

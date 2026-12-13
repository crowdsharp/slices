import ShannonKraftCodingDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace ShannonKraftCodingDag.ShannonExpectedLengthUpperWitness


theorem shannon_len_upper_ok : ShannonKraftCodingDag.Specs.ShannonExpectedLengthUpperWitnessSpec := by
  classical
  intro M P ℓ hM hP hmass hlen
  let i : Fin M := ⟨0, hM⟩
  have hlt (j : Fin M) := mul_lt_mul_of_pos_left (hlen j) (hP j)
  have hsum := Finset.sum_lt_sum (fun j (_ : j ∈ Finset.univ) => (hlt j).le)
    ⟨i, Finset.mem_univ _, hlt i⟩
  simp only [mul_add, mul_neg, mul_one, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    hmass] at hsum
  exact hsum

end ShannonKraftCodingDag.ShannonExpectedLengthUpperWitness

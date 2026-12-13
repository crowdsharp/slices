import WeylGershgorinRayleighDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace WeylGershgorinRayleighDag.SymmetricGershgorinQuadraticCapWitness

theorem symm_gershgorin_cap_ok : Specs.SymmetricGershgorinQuadraticCapWitnessSpec := by
  intro n A v R _ hsym hnorm hrow
  have pointwise (i j : Fin n) :
      |v i * A i j * v j| ≤ (v i ^ 2 * |A i j| + v j ^ 2 * |A i j|) / 2 := by
    have h : |v i| * |v j| ≤ (v i ^ 2 + v j ^ 2) / 2 := by
      nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
    calc
      |v i * A i j * v j| = |v i| * |v j| * |A i j| := by
        simp only [abs_mul]
        ring
      _ ≤ ((v i ^ 2 + v j ^ 2) / 2) * |A i j| :=
        mul_le_mul_of_nonneg_right h (abs_nonneg _)
      _ = _ := by ring
  have swap :
      (∑ i : Fin n, ∑ j : Fin n, v j ^ 2 * |A i j|) =
      ∑ i : Fin n, ∑ j : Fin n, v i ^ 2 * |A i j| := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hsym j i]
  calc
    |∑ i : Fin n, ∑ j : Fin n, v i * A i j * v j| ≤
        ∑ i : Fin n, ∑ j : Fin n, |v i * A i j * v j| :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : Fin n, ∑ j : Fin n,
         (v i ^ 2 * |A i j| + v j ^ 2 * |A i j|) / 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => pointwise i j
    _ = ∑ i : Fin n, v i ^ 2 * (∑ j : Fin n, |A i j|) := by
      simp only [← Finset.sum_div, Finset.sum_add_distrib, swap, Finset.mul_sum]
      ring
    _ ≤ ∑ i : Fin n, v i ^ 2 * R :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg _)
    _ = R := by rw [← Finset.sum_mul, hnorm, one_mul]

#print axioms symm_gershgorin_cap_ok
end WeylGershgorinRayleighDag.SymmetricGershgorinQuadraticCapWitness

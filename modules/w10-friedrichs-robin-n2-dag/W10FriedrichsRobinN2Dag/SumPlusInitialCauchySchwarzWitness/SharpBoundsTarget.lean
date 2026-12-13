import W10FriedrichsRobinN2Dag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace W10FriedrichsRobinN2Dag.SumPlusInitialCauchySchwarzWitness


theorem sum_plus_init_cs_ok : W10FriedrichsRobinN2Dag.Specs.SumPlusInitialCauchySchwarzWitnessSpec := by
  intro a d
  let f : Fin (2 + 1) → ℝ := Fin.cases a (fun i : Fin 2 => d i)
  have hs : (∑ i, f i) = a + (∑ j ∈ Finset.range 2, d j) := by
    rw [Fin.sum_univ_succ, Finset.sum_range]
    rfl
  have hs2 : (∑ i, f i ^ 2) = a ^ 2 + (∑ j ∈ Finset.range 2, d j ^ 2) := by
    rw [Fin.sum_univ_succ, Finset.sum_range]
    rfl
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (2 + 1))) f (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  rw [hs, hs2] at h
  simpa [mul_comm] using h

end W10FriedrichsRobinN2Dag.SumPlusInitialCauchySchwarzWitness

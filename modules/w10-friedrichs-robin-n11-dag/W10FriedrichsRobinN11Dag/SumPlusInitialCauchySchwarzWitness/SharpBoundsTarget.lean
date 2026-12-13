import W10FriedrichsRobinN11Dag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace W10FriedrichsRobinN11Dag.SumPlusInitialCauchySchwarzWitness


theorem sum_plus_init_cs_ok : W10FriedrichsRobinN11Dag.Specs.SumPlusInitialCauchySchwarzWitnessSpec := by
  intro a d
  let f : Fin (11 + 1) → ℝ := Fin.cases a (fun i : Fin 11 => d i)
  have hs : (∑ i, f i) = a + (∑ j ∈ Finset.range 11, d j) := by
    rw [Fin.sum_univ_succ, Finset.sum_range]
    rfl
  have hs2 : (∑ i, f i ^ 2) = a ^ 2 + (∑ j ∈ Finset.range 11, d j ^ 2) := by
    rw [Fin.sum_univ_succ, Finset.sum_range]
    rfl
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (11 + 1))) f (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
  rw [hs, hs2] at h
  simpa [mul_comm] using h

end W10FriedrichsRobinN11Dag.SumPlusInitialCauchySchwarzWitness

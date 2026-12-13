import W10FriedrichsRobinN4Dag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace W10FriedrichsRobinN4Dag.SumPlusInitialCauchySchwarzWitness

theorem sum_plus_init_cs_ok : Specs.SumPlusInitialCauchySchwarzWitnessSpec := by
  intro a d
  let v : Fin (4 + 1) → ℝ := Fin.cons a (fun i : Fin 4 => d i)
  have h : (∑ i, v i) ^ 2 ≤ (5 : ℝ) * ∑ i, (v i) ^ 2 := by
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin (4 + 1) => (1 : ℝ)) v
  rw [Fin.sum_univ_succ v, Fin.sum_univ_succ (fun i => (v i) ^ 2)] at h
  simpa only [v, Fin.cons_zero, Fin.cons_succ, ← Fin.sum_univ_eq_sum_range] using h

#print axioms sum_plus_init_cs_ok
end W10FriedrichsRobinN4Dag.SumPlusInitialCauchySchwarzWitness

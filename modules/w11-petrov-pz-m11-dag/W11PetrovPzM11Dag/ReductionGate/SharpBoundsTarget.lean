import W11PetrovPzM11Dag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace W11PetrovPzM11Dag.ReductionGate

theorem reduction_gate_ok : W11PetrovPzM11Dag.Specs.ReductionGateSpec := by
  intro htail hcs hmoment n w x hw hmass hmean hbound
  let S := Finset.univ.filter (fun i : Fin n => ((1 : ℝ) / 2) < x i)
  let y (i : Fin n) := x i - ((1 : ℝ) / 2)
  have hlower : (1 : ℝ) / 2 ≤ ∑ i ∈ S, w i * y i :=
    htail n w x hw hmass hmean
  have hsquare : ((1 : ℝ) / 2) ^ 2 ≤ (∑ i ∈ S, w i * y i) ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hlower 2
  have hmass_nonneg : 0 ≤ ∑ i ∈ S, w i := Finset.sum_nonneg fun i _ => hw i
  have hcap : (∑ i : Fin n, w i * (y i) ^ 2) ≤ (41 : ℝ) / 4 :=
    hmoment n w x hmass hmean hbound
  have hcompare := hsquare.trans
    ((hcs n w y S hw).trans (mul_le_mul_of_nonneg_left hcap hmass_nonneg))
  change (1 : ℝ) / 41 ≤ ∑ i ∈ S, w i
  linarith only [hcompare]

#print axioms reduction_gate_ok

end W11PetrovPzM11Dag.ReductionGate

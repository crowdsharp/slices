import W11PetrovPzM6Dag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W11PetrovPzM6Dag.ReductionGate


theorem reduction_gate_ok : W11PetrovPzM6Dag.Specs.ReductionGateSpec := by
  intro htail hcs hm n w x hw hmass hfirst hsecond
  let S := Finset.univ.filter (fun i : Fin n => (1 : ℝ) / 2 < x i)
  let mass := ∑ i ∈ S, w i
  let tail := ∑ i ∈ S, w i * (x i - (1 : ℝ) / 2)
  let moment := ∑ i : Fin n, w i * (x i - (1 : ℝ) / 2) ^ 2
  have hl : (1 : ℝ) / 2 ≤ tail := htail n w x hw hmass hfirst
  have hc : tail ^ 2 ≤ mass * moment := hcs n w (fun i => x i - (1 : ℝ) / 2) S hw
  have hmom : moment ≤ (21 : ℝ) / 4 := hm n w x hmass hfirst hsecond
  have hmass0 : 0 ≤ mass := Finset.sum_nonneg (fun i _ => hw i)
  have hscaled := mul_le_mul_of_nonneg_left hmom hmass0
  have hsquare : (1 : ℝ) / 4 ≤ tail ^ 2 := by
    nlinarith only [hl, sq_nonneg (tail - (1 : ℝ) / 2)]
  change (1 : ℝ) / 21 ≤ mass
  nlinarith only [hsquare, hc, hscaled]

end W11PetrovPzM6Dag.ReductionGate

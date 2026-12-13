import RaoBlackwellDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace RaoBlackwellDag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec := by
  intro _ tower orth Om Sig _ _ p delta S hp _
  let d := Specs.fiberCondMean p delta S
  let μ := ∑ x : Om, delta x * p x
  change (∑ x : Om, d x * p x) = μ ∧ _
  refine ⟨tower p delta S hp, ?_⟩
  have horth : (∑ x : Om, (d x - μ) * (delta x - d x) * p x) = 0 := orth p delta S μ hp
  calc
    _ = ∑ x : Om, ((d x - μ)^2 * p x + (delta x - d x)^2 * p x +
      2 * ((d x - μ) * (delta x - d x) * p x)) := by
        apply Finset.sum_congr rfl
        intro x _
        ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, horth, mul_zero, add_zero]

#print axioms reduction_gate_ok

end RaoBlackwellDag.ReductionGate

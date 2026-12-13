import RaoBlackwellDag.Specs
import RaoBlackwellDag.ZeroMassFiberAdapter
import RaoBlackwellDag.FiberTowerExpectationWitness
import RaoBlackwellDag.CrossTermOrthogonalityWitness
import RaoBlackwellDag.ReductionGate

open scoped Classical

namespace SharpBounds

noncomputable def fiberCondMean {Om Sig : Type} [Fintype Om] [DecidableEq Sig]
    (p delta : Om → ℝ) (S : Om → Sig) (x : Om) : ℝ :=
  let fib := Finset.univ.filter (fun y : Om => S y = S x)
  let mass := fib.sum p
  if mass = 0 then 0 else (fib.sum (fun y => delta y * p y)) / mass

def target_conjecture : Prop :=
  ∀ {Om Sig : Type} [Fintype Om] [DecidableEq Sig] (p delta : Om → ℝ) (S : Om → Sig),
    (∀ x : Om, 0 ≤ p x) →
    (∑ x : Om, p x = 1) →
    let deltaStar : Om → ℝ := fiberCondMean p delta S
    let mu : ℝ := ∑ x : Om, delta x * p x
    (∑ x : Om, deltaStar x * p x = mu) ∧
    (∑ x : Om, (delta x - mu) ^ 2 * p x) =
      (∑ x : Om, (deltaStar x - mu) ^ 2 * p x) + (∑ x : Om, (delta x - deltaStar x) ^ 2 * p x)

example : target_conjecture = RaoBlackwellDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  RaoBlackwellDag.ReductionGate.reduction_gate_ok
    RaoBlackwellDag.ZeroMassFiberAdapter.zero_mass_fiber_ok
    RaoBlackwellDag.FiberTowerExpectationWitness.fiber_tower_expectation_ok
    RaoBlackwellDag.CrossTermOrthogonalityWitness.cross_term_orthogonality_ok

end SharpBounds

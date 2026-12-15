import HedgeRegretDag.Specs
import HedgeRegretDag.HoeffdingUnitLossCgfEighthWitness
import HedgeRegretDag.PotentialTelescopingParametricRegretWitness
import HedgeRegretDag.OptimalHedgeStepSizeEvaluationAdapter
import HedgeRegretDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (N T : ℕ) (ℓ : ℕ → Fin N → ℝ),
    2 ≤ N → 1 ≤ T →
    (∀ (t : ℕ) (i : Fin N), 0 ≤ ℓ t i ∧ ℓ t i ≤ 1) →
    let η : ℝ := Real.sqrt ((8 * Real.log (N : ℝ)) / (T : ℝ))
    let w : ℕ → Fin N → ℝ := fun t i => Real.exp (-η * ∑ s ∈ Finset.range t, ℓ s i)
    ∀ i_star : Fin N,
      (∑ t ∈ Finset.range T, ((∑ i : Fin N, w t i * ℓ t i) / (∑ i : Fin N, w t i))) -
        (∑ t ∈ Finset.range T, ℓ t i_star) ≤
      Real.sqrt ((1 / 2 : ℝ) * (T : ℝ) * Real.log (N : ℝ))

example : target_conjecture = HedgeRegretDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
HedgeRegretDag.ReductionGate.reduction_gate_ok
    HedgeRegretDag.PotentialTelescopingParametricRegretWitness.potential_telescope_hedge_ok
    HedgeRegretDag.OptimalHedgeStepSizeEvaluationAdapter.optimal_hedge_eta_ok

end SharpBounds

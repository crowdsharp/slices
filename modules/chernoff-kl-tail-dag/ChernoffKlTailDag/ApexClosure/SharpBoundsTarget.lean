import ChernoffKlTailDag.Specs
import ChernoffKlTailDag.LogOddsTiltingNonnegAdapter
import ChernoffKlTailDag.CramerChernoffLegendreIdentityWitness
import ChernoffKlTailDag.BinaryKlQuadraticHoeffdingWitness
import ChernoffKlTailDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (p a : ℝ),
    0 < p → p ≤ a → a < 1 →
    ∃ t : ℝ, 0 ≤ t ∧
      Real.exp (-t * a) * (1 - p + p * Real.exp t) =
        Real.exp (-(a * Real.log (a / p) + (1 - a) * Real.log ((1 - a) / (1 - p)))) ∧
      2 * ((a - p) ^ 2) ≤ a * Real.log (a / p) + (1 - a) * Real.log ((1 - a) / (1 - p))

example : target_conjecture = ChernoffKlTailDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  ChernoffKlTailDag.ReductionGate.reduction_gate_ok
    ChernoffKlTailDag.CramerChernoffLegendreIdentityWitness.cramer_chernoff_id_ok
    ChernoffKlTailDag.BinaryKlQuadraticHoeffdingWitness.binary_kl_hoeffding_ok

end SharpBounds

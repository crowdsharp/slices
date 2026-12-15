import MengerDualityDag.Specs
namespace MengerDualityDag.ReductionGate
open MengerDualityDag.Specs
theorem reduction_gate_ok : ReductionGateSpec := by
  intro base decrease augment n arc s t k hst harc
  change NoSmallSeparator n arc s t k → HasDisjointPaths n arc s t k
  induction k with
  | zero =>
    intro _
    exact (base n arc s t hst harc).1
  | succ k ih =>
    intro h
    exact augment n arc s t k hst harc (ih (decrease n arc s t k h)) h
#print axioms reduction_gate_ok
end MengerDualityDag.ReductionGate

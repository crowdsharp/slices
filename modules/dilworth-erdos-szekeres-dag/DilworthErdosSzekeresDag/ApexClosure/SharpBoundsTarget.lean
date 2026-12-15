import DilworthErdosSzekeresDag.Specs
import DilworthErdosSzekeresDag.ZeroParameterSingletonSubseqEliminator
import DilworthErdosSzekeresDag.GridLabelPigeonholeCollisionAdapter
import DilworthErdosSzekeresDag.PositiveParamsSeidenbergLabelWitness
import DilworthErdosSzekeresDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (a b : ℕ) (x : Fin (a * b + 1) → ℝ),
    (∃ (f : Fin (a + 1) → Fin (a * b + 1)),
      StrictMono f ∧ ∀ i j : Fin (a + 1), i ≤ j → x (f i) ≤ x (f j)) ∨
    (∃ (g : Fin (b + 1) → Fin (a * b + 1)),
      StrictMono g ∧ ∀ i j : Fin (b + 1), i < j → x (g j) < x (g i))

example : target_conjecture = DilworthErdosSzekeresDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  DilworthErdosSzekeresDag.ReductionGate.reduction_gate_ok
    DilworthErdosSzekeresDag.ZeroParameterSingletonSubseqEliminator.zero_param_subseq_ok
    DilworthErdosSzekeresDag.PositiveParamsSeidenbergLabelWitness.seidenberg_real_es_ok

end SharpBounds

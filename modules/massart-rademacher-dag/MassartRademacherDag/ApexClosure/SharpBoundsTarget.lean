import MassartRademacherDag.Specs
import MassartRademacherDag.ZeroRadiusMassartEliminator
import MassartRademacherDag.RademacherCoshMgfBoundWitness
import MassartRademacherDag.PositiveRadiusSoftmaxMassartWitness
import MassartRademacherDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (N m : ℕ) (R : ℝ) (v : Fin N → Fin m → ℝ) (choice : (Fin m → Bool) → Fin N),
    2 ≤ N → 0 ≤ R →
    (∀ j : Fin N, (∑ i : Fin m, (v j i) ^ 2) ≤ R ^ 2) →
    (((1 : ℝ) / ((2 : ℝ) ^ m)) *
      ∑ σ : Fin m → Bool,
        ∑ i : Fin m, (if σ i then v (choice σ) i else -v (choice σ) i)) ≤
      Real.sqrt (2 * Real.log (N : ℝ)) * R

example : target_conjecture = MassartRademacherDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  MassartRademacherDag.ReductionGate.reduction_gate_ok
    MassartRademacherDag.ZeroRadiusMassartEliminator.zero_radius_massart_ok
    MassartRademacherDag.PositiveRadiusSoftmaxMassartWitness.pos_radius_softmax_massart_ok

end SharpBounds

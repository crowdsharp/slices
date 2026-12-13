import DpAdaptiveCompositionDag.Specs
import DpAdaptiveCompositionDag.JointEventFiberSumAdapter
import DpAdaptiveCompositionDag.BoundedFunctionDpExpectationWitness
import DpAdaptiveCompositionDag.ClampedSecondStageFiberBoundWitness
import DpAdaptiveCompositionDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (Y₁ Y₂ : ℕ) (ε₁ δ₁ ε₂ δ₂ : ℝ)
    (M₁ M₁' : Fin Y₁ → ℝ) (M₂ M₂' : Fin Y₁ → Fin Y₂ → ℝ),
    0 ≤ ε₁ → 0 ≤ δ₁ → 0 ≤ ε₂ → 0 ≤ δ₂ →
    (∀ y₁ : Fin Y₁, 0 ≤ M₁ y₁ ∧ 0 ≤ M₁' y₁) →
    (∑ y₁ : Fin Y₁, M₁ y₁ = 1) → (∑ y₁ : Fin Y₁, M₁' y₁ = 1) →
    (∀ (y₁ : Fin Y₁) (y₂ : Fin Y₂), 0 ≤ M₂ y₁ y₂ ∧ 0 ≤ M₂' y₁ y₂) →
    (∀ y₁ : Fin Y₁, (∑ y₂ : Fin Y₂, M₂ y₁ y₂ = 1) ∧ (∑ y₂ : Fin Y₂, M₂' y₁ y₂ = 1)) →
    (∀ S₁ : Finset (Fin Y₁), (∑ y₁ ∈ S₁, M₁ y₁) ≤ Real.exp ε₁ * (∑ y₁ ∈ S₁, M₁' y₁) + δ₁) →
    (∀ (y₁ : Fin Y₁) (S₂ : Finset (Fin Y₂)), (∑ y₂ ∈ S₂, M₂ y₁ y₂) ≤ Real.exp ε₂ * (∑ y₂ ∈ S₂, M₂' y₁ y₂) + δ₂) →
    ∀ E : Finset (Fin Y₁ × Fin Y₂),
      (∑ p ∈ E, M₁ p.1 * M₂ p.1 p.2) ≤
        Real.exp (ε₁ + ε₂) * (∑ p ∈ E, M₁' p.1 * M₂' p.1 p.2) + δ₁ + δ₂

example : target_conjecture = DpAdaptiveCompositionDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  DpAdaptiveCompositionDag.ReductionGate.reduction_gate_ok
    DpAdaptiveCompositionDag.JointEventFiberSumAdapter.joint_event_fiber_sum_ok
    DpAdaptiveCompositionDag.BoundedFunctionDpExpectationWitness.bounded_fn_dp_expect_ok
    DpAdaptiveCompositionDag.ClampedSecondStageFiberBoundWitness.clamped_second_stage_ok

end SharpBounds

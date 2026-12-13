import NeymanPearsonUmpDag.Specs
import NeymanPearsonUmpDag.PointwiseLikelihoodRatioAlignmentWitness
import NeymanPearsonUmpDag.LagrangianPowerExcessLowerWitness
import NeymanPearsonUmpDag.NonnegMultiplierSlackAdapter
import NeymanPearsonUmpDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (p0 p1 φStar φ : Ω → ℝ) (k : ℝ),
    0 ≤ k →
    (∀ x : Ω, 0 ≤ φ x ∧ φ x ≤ 1) →
    (∀ x : Ω, 0 ≤ φStar x ∧ φStar x ≤ 1) →
    (∀ x : Ω, k * p0 x < p1 x → φStar x = 1) →
    (∀ x : Ω, p1 x < k * p0 x → φStar x = 0) →
    (∑ x : Ω, φ x * p0 x) ≤ (∑ x : Ω, φStar x * p0 x) →
    (∑ x : Ω, φ x * p1 x) ≤ (∑ x : Ω, φStar x * p1 x)

example : target_conjecture = NeymanPearsonUmpDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
NeymanPearsonUmpDag.ReductionGate.reduction_gate_ok
    NeymanPearsonUmpDag.PointwiseLikelihoodRatioAlignmentWitness.pointwise_lr_align_ok
    NeymanPearsonUmpDag.LagrangianPowerExcessLowerWitness.lagrangian_np_excess_ok
    NeymanPearsonUmpDag.NonnegMultiplierSlackAdapter.nonneg_mult_slack_ok

end SharpBounds

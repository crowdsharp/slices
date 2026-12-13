import CramerRaoFisherDag.Specs
import CramerRaoFisherDag.CenteredScoreCovarianceIdentityWitness
import CramerRaoFisherDag.PositiveWeightCauchySchwarzLagrangeWitness
import CramerRaoFisherDag.ScoreDivisionCancellationAdapter
import CramerRaoFisherDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ {Ω : Type} [Fintype Ω] (p dp T : Ω → ℝ),
    (∀ x : Ω, 0 < p x) →
    (∑ x : Ω, p x = 1) →
    (∑ x : Ω, dp x = 0) →
    let mu : ℝ := ∑ x : Ω, T x * p x
    let gPrime : ℝ := ∑ x : Ω, T x * dp x
    let varT : ℝ := ∑ x : Ω, (T x - mu) ^ 2 * p x
    let fisherI : ℝ := ∑ x : Ω, ((dp x / p x) ^ 2) * p x
    gPrime ^ 2 ≤ varT * fisherI

example : target_conjecture = CramerRaoFisherDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  CramerRaoFisherDag.ReductionGate.reduction_gate_ok
    CramerRaoFisherDag.CenteredScoreCovarianceIdentityWitness.centered_score_cov_ok
    CramerRaoFisherDag.PositiveWeightCauchySchwarzLagrangeWitness.pos_weight_cs_cr_ok
    CramerRaoFisherDag.ScoreDivisionCancellationAdapter.score_div_cancel_ok

end SharpBounds

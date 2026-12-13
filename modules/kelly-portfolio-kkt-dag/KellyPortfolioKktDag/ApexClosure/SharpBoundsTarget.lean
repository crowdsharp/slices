import KellyPortfolioKktDag.Specs
import KellyPortfolioKktDag.PositivePortfolioReturnDenominatorAdapter
import KellyPortfolioKktDag.NumeraireConditionImpliesLogOptimalWitness
import KellyPortfolioKktDag.LogOptimalImpliesNumeraireConditionWitness
import KellyPortfolioKktDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (S d : ℕ) (p : Fin S → ℝ) (R : Fin S → Fin d → ℝ) (w_star : Fin d → ℝ),
    1 ≤ S → 1 ≤ d →
    (∀ s : Fin S, 0 < p s) → (∑ s : Fin S, p s = 1) →
    (∀ s : Fin S, ∀ j : Fin d, 0 < R s j) →
    (∀ j : Fin d, 0 ≤ w_star j) → (∑ j : Fin d, w_star j = 1) →
    ((∀ w : Fin d → ℝ, (∀ j : Fin d, 0 ≤ w j) → (∑ j : Fin d, w j = 1) →
        (∑ s : Fin S, p s * Real.log (∑ j : Fin d, w j * R s j)) ≤
        (∑ s : Fin S, p s * Real.log (∑ j : Fin d, w_star j * R s j))) ↔
     (∀ j : Fin d,
        (∑ s : Fin S, p s * ((R s j) / (∑ k : Fin d, w_star k * R s k))) ≤ 1))

example : target_conjecture = KellyPortfolioKktDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  KellyPortfolioKktDag.ReductionGate.reduction_gate_ok
    KellyPortfolioKktDag.NumeraireConditionImpliesLogOptimalWitness.numeraire_to_kelly_ok
    KellyPortfolioKktDag.LogOptimalImpliesNumeraireConditionWitness.kelly_to_numeraire_ok

end SharpBounds

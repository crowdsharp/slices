import VcgTruthfulMechanismDag.Specs
import VcgTruthfulMechanismDag.ClarkePivotNonnegativityWitness
import VcgTruthfulMechanismDag.VcgIndividualRationalityWitness
import VcgTruthfulMechanismDag.GrovesDominantStrategyTruthfulnessWitness
import VcgTruthfulMechanismDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n K : ℕ) (v b : Fin n → Fin K → ℝ) (ω_truth ω_lie : Fin K) (ω_without : Fin n → Fin K),
    1 ≤ K →
    (∀ (i : Fin n) (ω : Fin K), 0 ≤ v i ω) →
    (∀ ω : Fin K, (∑ j : Fin n, b j ω) ≤ (∑ j : Fin n, b j ω_lie)) →
    (∀ (i : Fin n) (ω : Fin K),
      (v i ω + ∑ j ∈ Finset.univ.erase i, b j ω) ≤ (v i ω_truth + ∑ j ∈ Finset.univ.erase i, b j ω_truth)) →
    (∀ (i : Fin n) (ω : Fin K),
      (∑ j ∈ Finset.univ.erase i, b j ω) ≤ (∑ j ∈ Finset.univ.erase i, b j (ω_without i))) →
    ∀ i : Fin n,
      let p_truth := (∑ j ∈ Finset.univ.erase i, b j (ω_without i)) - (∑ j ∈ Finset.univ.erase i, b j ω_truth)
      let p_lie   := (∑ j ∈ Finset.univ.erase i, b j (ω_without i)) - (∑ j ∈ Finset.univ.erase i, b j ω_lie)
      0 ≤ p_truth ∧ p_truth ≤ v i ω_truth ∧ (v i ω_lie - p_lie ≤ v i ω_truth - p_truth)

example : target_conjecture = VcgTruthfulMechanismDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
VcgTruthfulMechanismDag.ReductionGate.reduction_gate_ok
    VcgTruthfulMechanismDag.ClarkePivotNonnegativityWitness.clarke_pivot_nonneg_ok
    VcgTruthfulMechanismDag.VcgIndividualRationalityWitness.vcg_indiv_rational_ok
    VcgTruthfulMechanismDag.GrovesDominantStrategyTruthfulnessWitness.groves_truthfulness_ok

end SharpBounds

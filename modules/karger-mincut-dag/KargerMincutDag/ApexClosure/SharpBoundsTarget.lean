import KargerMincutDag.Specs
import KargerMincutDag.MinDegreeTotalWeightLowerAdapter
import KargerMincutDag.SingleStepMincutHitCapWitness
import KargerMincutDag.TelescopingContractionProductWitness
import KargerMincutDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  (∀ (n : ℕ) (W : Fin n → Fin n → ℝ) (S : Finset (Fin n)) (c : ℝ),
    2 ≤ n → 0 < c →
    (∀ i j : Fin n, 0 ≤ W i j ∧ W i j = W j i) →
    (∀ i : Fin n, c ≤ ∑ j : Fin n, W i j) →
    (∑ i ∈ S, ∑ j ∈ Sᶜ, W i j) ≤ c →
    (∑ i ∈ S, ∑ j ∈ Sᶜ, W i j) / ((1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n, W i j) ≤ 2 / (n : ℝ)) ∧
  (∀ n : ℕ, 2 ≤ n →
    (∏ k ∈ Finset.Icc 3 n, (1 - 2 / (k : ℝ))) = 2 / ((n : ℝ) * ((n : ℝ) - 1)))

example : target_conjecture = KargerMincutDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
KargerMincutDag.ReductionGate.reduction_gate_ok
    KargerMincutDag.SingleStepMincutHitCapWitness.single_step_karger_hit_ok
    KargerMincutDag.TelescopingContractionProductWitness.telescoping_karger_prod_ok

end SharpBounds

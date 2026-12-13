import ShannonKraftCodingDag.Specs
import ShannonKraftCodingDag.KraftGibbsEntropyLowerWitness
import ShannonKraftCodingDag.ShannonLengthsKraftFeasibleWitness
import ShannonKraftCodingDag.ShannonExpectedLengthUpperWitness
import ShannonKraftCodingDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  (∀ (M : ℕ) (P : Fin M → ℝ) (ℓ : Fin M → ℕ),
    1 ≤ M →
    (∀ i : Fin M, 0 < P i) → (∑ i : Fin M, P i = 1) →
    (∑ i : Fin M, ((1 / 2 : ℝ) ^ (ℓ i))) ≤ 1 →
    (- ∑ i : Fin M, P i * (Real.log (P i) / Real.log 2)) ≤ ∑ i : Fin M, P i * (ℓ i : ℝ)) ∧
  (∀ (M : ℕ) (P : Fin M → ℝ) (ℓ : Fin M → ℕ),
    1 ≤ M →
    (∀ i : Fin M, 0 < P i) → (∑ i : Fin M, P i = 1) →
    (∀ i : Fin M, -(Real.log (P i) / Real.log 2) ≤ (ℓ i : ℝ) ∧ (ℓ i : ℝ) < -(Real.log (P i) / Real.log 2) + 1) →
    ((∑ i : Fin M, ((1 / 2 : ℝ) ^ (ℓ i))) ≤ 1) ∧
    (∑ i : Fin M, P i * (ℓ i : ℝ)) < (- ∑ i : Fin M, P i * (Real.log (P i) / Real.log 2)) + 1)

example : target_conjecture = ShannonKraftCodingDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  ShannonKraftCodingDag.ReductionGate.reduction_gate_ok
    ShannonKraftCodingDag.KraftGibbsEntropyLowerWitness.kraft_gibbs_lower_ok
    ShannonKraftCodingDag.ShannonLengthsKraftFeasibleWitness.shannon_kraft_feas_ok
    ShannonKraftCodingDag.ShannonExpectedLengthUpperWitness.shannon_len_upper_ok

end SharpBounds

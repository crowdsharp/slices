import CollatzWielandtPerronDag.Specs
import CollatzWielandtPerronDag.LeftPerronInnerProductBalanceAdapter
import CollatzWielandtPerronDag.CollatzWielandtMinRatioLowerWitness
import CollatzWielandtPerronDag.CollatzWielandtMaxRatioUpperWitness
import CollatzWielandtPerronDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (A : Fin n → Fin n → ℝ) (u x : Fin n → ℝ) (ρ : ℝ),
    1 ≤ n →
    (∀ i j : Fin n, 0 ≤ A i j) →
    (∀ i : Fin n, 0 < u i ∧ 0 < x i) →
    (∀ j : Fin n, (∑ i : Fin n, u i * A i j) = ρ * u j) →
    (∃ i_min : Fin n, ((∑ j : Fin n, A i_min j * x j) / x i_min) ≤ ρ) ∧
    (∃ i_max : Fin n, ρ ≤ ((∑ j : Fin n, A i_max j * x j) / x i_max))

example : target_conjecture = CollatzWielandtPerronDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  CollatzWielandtPerronDag.ReductionGate.reduction_gate_ok
    CollatzWielandtPerronDag.CollatzWielandtMinRatioLowerWitness.cw_min_ratio_lower_ok
    CollatzWielandtPerronDag.CollatzWielandtMaxRatioUpperWitness.cw_max_ratio_upper_ok

end SharpBounds

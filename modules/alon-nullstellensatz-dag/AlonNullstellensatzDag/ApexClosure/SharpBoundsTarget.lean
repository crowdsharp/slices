import AlonNullstellensatzDag.Specs
import AlonNullstellensatzDag.ZeroVarConstantAdapter
import AlonNullstellensatzDag.UnivariateGridVanishingAdapter
import AlonNullstellensatzDag.InductiveGridSliceWitness
import AlonNullstellensatzDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ) (t : Fin n → ℕ) (P : MvPolynomial (Fin n) ℝ) (S : Fin n → Finset ℝ),
    P.totalDegree ≤ (∑ i : Fin n, t i) →
    P.coeff (Finsupp.equivFunOnFinite.symm t) ≠ 0 →
    (∀ i : Fin n, t i < (S i).card) →
    ∃ s : Fin n → ℝ, (∀ i : Fin n, s i ∈ S i) ∧ MvPolynomial.eval s P ≠ 0

example : target_conjecture = AlonNullstellensatzDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  AlonNullstellensatzDag.ReductionGate.reduction_gate_ok
    AlonNullstellensatzDag.ZeroVarConstantAdapter.zero_var_constant_ok
    AlonNullstellensatzDag.UnivariateGridVanishingAdapter.univariate_grid_vanishing_ok
    AlonNullstellensatzDag.InductiveGridSliceWitness.inductive_grid_slice_ok

end SharpBounds

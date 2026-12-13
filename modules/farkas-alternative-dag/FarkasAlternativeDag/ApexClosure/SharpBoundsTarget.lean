import FarkasAlternativeDag.Specs
import FarkasAlternativeDag.WeakFarkasDualNonnegativityWitness
import FarkasAlternativeDag.NonzeroVectorPositiveNormSqAdapter
import FarkasAlternativeDag.ProjectedResidualSeparatingDualWitness
import FarkasAlternativeDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  (∀ (m n : ℕ) (A : Fin m → Fin n → ℝ) (b y : Fin m → ℝ) (x : Fin n → ℝ),
    (∀ j : Fin n, 0 ≤ x j) →
    (∀ i : Fin m, (∑ j : Fin n, A i j * x j) = b i) →
    (∀ j : Fin n, 0 ≤ ∑ i : Fin m, A i j * y i) →
    0 ≤ ∑ i : Fin m, b i * y i) ∧
  (∀ (m n : ℕ) (A : Fin m → Fin n → ℝ) (b : Fin m → ℝ) (x_hat : Fin n → ℝ),
    (∀ j : Fin n, 0 ≤ x_hat j) →
    (∃ i : Fin m, b i ≠ ∑ j : Fin n, A i j * x_hat j) →
    (∀ j : Fin n, (∑ i : Fin m, A i j * (b i - ∑ k : Fin n, A i k * x_hat k)) ≤ 0) →
    (∑ j : Fin n, x_hat j * (∑ i : Fin m, A i j * (b i - ∑ k : Fin n, A i k * x_hat k)) = 0) →
    ∃ y : Fin m → ℝ,
      (∀ j : Fin n, 0 ≤ ∑ i : Fin m, A i j * y i) ∧
      (∑ i : Fin m, b i * y i) < 0)

example : target_conjecture = FarkasAlternativeDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  FarkasAlternativeDag.ReductionGate.reduction_gate_ok
    FarkasAlternativeDag.WeakFarkasDualNonnegativityWitness.weak_farkas_nonneg_ok
    FarkasAlternativeDag.ProjectedResidualSeparatingDualWitness.projected_residual_sep_ok

end SharpBounds

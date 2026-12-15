import ShapleyValueUniqueDag.Specs
import ShapleyValueUniqueDag.ShapleyFormulaEfficiencyAndNullWitness
import ShapleyValueUniqueDag.UnanimityGameUniqueAllocationWitness
import ShapleyValueUniqueDag.LinearAxiomaticUniquenessShapleyWitness
import ShapleyValueUniqueDag.ReductionGate

open scoped Classical

namespace SharpBounds

def target_conjecture : Prop :=
  ∀ (n : ℕ), 1 ≤ n →
    let shapley : (Finset (Fin n) → ℝ) → Fin n → ℝ :=
      fun v i =>
        (1 / (Nat.factorial n : ℝ)) *
        ∑ π : Equiv.Perm (Fin n),
          let pre := Finset.univ.filter (fun j : Fin n => π j < π i)
          v (insert i pre) - v pre
    (∀ v : Finset (Fin n) → ℝ, v ∅ = 0 → ∑ i : Fin n, shapley v i = v Finset.univ) ∧
    (∀ (v : Finset (Fin n) → ℝ) (i : Fin n),
      (∀ S : Finset (Fin n), v (insert i S) = v S) → shapley v i = 0) ∧
    (∀ ψ : (Finset (Fin n) → ℝ) → Fin n → ℝ,
      (∀ (a b : ℝ) (v w : Finset (Fin n) → ℝ), ∀ i : Fin n,
        ψ (fun S => a * v S + b * w S) i = a * ψ v i + b * ψ w i) →
      (∀ v : Finset (Fin n) → ℝ, v ∅ = 0 → ∑ i : Fin n, ψ v i = v Finset.univ) →
      (∀ (v : Finset (Fin n) → ℝ) (i j : Fin n),
        (∀ S : Finset (Fin n), i ∉ S → j ∉ S → v (insert i S) = v (insert j S)) → ψ v i = ψ v j) →
      (∀ (v : Finset (Fin n) → ℝ) (i : Fin n),
        (∀ S : Finset (Fin n), v (insert i S) = v S) → ψ v i = 0) →
      ∀ v : Finset (Fin n) → ℝ, v ∅ = 0 → ∀ i : Fin n, ψ v i = shapley v i)

example : target_conjecture = ShapleyValueUniqueDag.Specs.ApexTargetSpec := rfl

theorem target_theorem : target_conjecture :=
  ShapleyValueUniqueDag.ReductionGate.reduction_gate_ok
    ShapleyValueUniqueDag.ShapleyFormulaEfficiencyAndNullWitness.shapley_eff_null_ok
    ShapleyValueUniqueDag.LinearAxiomaticUniquenessShapleyWitness.linear_unique_shapley_ok

end SharpBounds

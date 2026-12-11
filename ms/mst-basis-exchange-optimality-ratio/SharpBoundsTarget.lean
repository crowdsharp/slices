import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Matroid / MST Basis-Exchange Global Optimality Ratio (w(T) ≤ C · w(T')) (`mst-basis-exchange-optimality-ratio`):
    Exact optimality factor C = 1 for greedy matroid / Kruskal MST basis exchange. -/
def MstBasisExchangeOptimalityRatioBound (C : ℝ) : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ) (T T' : Finset (Fin m)) (φ : Fin m → Fin m),
    (∀ f ∈ T', 0 ≤ w f) →
    (∀ e ∈ T, φ e ∈ T' ∧ w e ≤ w (φ e)) →
    (∀ e₁ ∈ T, ∀ e₂ ∈ T, φ e₁ = φ e₂ → e₁ = e₂) →
    (∑ e ∈ T, w e) ≤ C * (∑ f ∈ T', w f)

end SharpBounds

namespace SharpBounds
theorem target_bound : MstBasisExchangeOptimalityRatioBound (1) := by
  intro m w T U φ hw h hinj
  rw [one_mul]
  calc
    _ ≤ ∑ e ∈ T, w (φ e) := Finset.sum_le_sum fun e he => (h e he).2
    _ = ∑ f ∈ T.image φ, w f := (Finset.sum_image (fun e he f hf eq => hinj e he f hf eq)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (by
      intro f hf
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hf
      exact (h e he).1) (fun f hf _ => hw f hf)
end SharpBounds

#print axioms SharpBounds.target_bound

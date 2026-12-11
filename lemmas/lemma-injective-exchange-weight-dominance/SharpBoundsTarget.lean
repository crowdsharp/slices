import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Bijective Basis-Exchange Non-Negative Weight Dominance Lemma (`lemma-injective-exchange-weight-dominance`): If φ maps basis T injectively into non-negative-weight spanning set T' with w(e) ≤ w(φ(e)) on every element, then total weight of T is at most total weight of T'. -/
def lemma_injective_exchange_weight_dominance_spec : Prop :=
  ∀ (m : ℕ) (w : Fin m → ℝ) (T T' : Finset (Fin m)) (φ : Fin m → Fin m),
    (∀ f ∈ T', 0 ≤ w f) →
    (∀ e ∈ T, φ e ∈ T' ∧ w e ≤ w (φ e)) →
    (∀ e₁ ∈ T, ∀ e₂ ∈ T, φ e₁ = φ e₂ → e₁ = e₂) →
    (∑ e ∈ T, w e) ≤ (∑ f ∈ T', w f)

theorem target_lemma : lemma_injective_exchange_weight_dominance_spec := by
  intro m w T U φ hw h hinj
  calc
    _ ≤ ∑ e ∈ T, w (φ e) := Finset.sum_le_sum fun e he => (h e he).2
    _ = ∑ f ∈ T.image φ, w f := (Finset.sum_image (fun e he f hf eq => hinj e he f hf eq)).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (by
      intro f hf
      obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hf
      exact (h e he).1) (fun f hf _ => hw f hf)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

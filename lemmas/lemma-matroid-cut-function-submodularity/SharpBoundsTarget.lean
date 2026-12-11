import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Matroid Intersection Cut Function Submodularity (f(U) = r₁(U) + r₂(E \ U) Is Submodular) (`lemma-matroid-cut-function-submodularity`): Because E \ (X ∩ Y) = (E \ X) ∪ (E \ Y) and E \ (X ∪ Y) = (E \ X) ∩ (E \ Y), adding the submodular inequalities of r₁ on (X, Y) and r₂ on (E \ X, E \ Y) proves submodularity of f! -/
def lemma_matroid_cut_function_submodularity_spec : Prop :=
  ∀ (n : ℕ) (r₁ r₂ : Finset (Fin n) → ℕ) (X Y : Finset (Fin n)),
    (∀ A B : Finset (Fin n), r₁ (A ∩ B) + r₁ (A ∪ B) ≤ r₁ A + r₁ B) →
    (∀ A B : Finset (Fin n), r₂ (A ∩ B) + r₂ (A ∪ B) ≤ r₂ A + r₂ B) →
    let f := fun U : Finset (Fin n) => r₁ U + r₂ (Finset.univ \ U)
    f (X ∩ Y) + f (X ∪ Y) ≤ f X + f Y

theorem target_lemma : lemma_matroid_cut_function_submodularity_spec := by
  intro n r₁ r₂ X Y h₁ h₂
  dsimp only
  have hu : Finset.univ \ (X ∩ Y) = (Finset.univ \ X) ∪ (Finset.univ \ Y) := by ext i; simp; tauto
  have hi : Finset.univ \ (X ∪ Y) = (Finset.univ \ X) ∩ (Finset.univ \ Y) := by ext i; simp
  rw [hu, hi]
  have a := h₁ X Y
  have b := h₂ (Finset.univ \ X) (Finset.univ \ Y)
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

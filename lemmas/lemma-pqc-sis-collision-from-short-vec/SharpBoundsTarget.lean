import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# SIS Short-Vector Collision Principle: A x₁ = A x₂ ⇒ A(x₁ - x₂) = 0
CrowdSharp Structural Lemma `lemma-pqc-sis-collision-from-short-vec` (`summit-post-quantum-lwe-sis-lattices`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-pqc-sis-collision-from-short-vec`. -/
def pqc_sis_collision_from_short_vec : Prop :=
  ∀ (q m n : ℕ) (A : Fin m → Fin n → ZMod q) (x₁ x₂ : Fin n → ZMod q),
    (∀ i, ∑ j, A i j * x₁ j = ∑ j, A i j * x₂ j) →
    (∀ i, ∑ j, A i j * (x₁ j - x₂ j) = 0)

theorem target_lemma : pqc_sis_collision_from_short_vec := by
  intro q m n A x₁ x₂ h i
  simp only [mul_sub, Finset.sum_sub_distrib, h i, sub_self]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Farkas Weak Alternative (A x = b, x ≥ 0 and Aᵀ y ≥ 0 Imply ⟨b, y⟩ ≥ 0) (`lemma-farkas-easy-weak-alternative`): Immediate soundness of Farkas infeasibility certificates: any dual vector y with Aᵀ y ≥ 0 and ⟨b, y⟩ < 0 rules out all x ≥ 0 with A x = b. -/
def lemma_farkas_easy_weak_alternative_spec : Prop :=
  ∀ (m n : ℕ) (A : Fin m → Fin n → ℝ) (b y : Fin m → ℝ) (x : Fin n → ℝ),
    (∀ j : Fin n, 0 ≤ x j) →
    (∀ i : Fin m, (∑ j : Fin n, A i j * x j) = b i) →
    (∀ j : Fin n, 0 ≤ ∑ i : Fin m, A i j * y i) →
    0 ≤ ∑ i : Fin m, b i * y i

private theorem dualPair {m n : ℕ} (A : Fin m → Fin n → ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    (∑ i, (∑ j, A i j*x j)*y i) = ∑ j, x j*(∑ i, A i j*y i) := by
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ac_rfl

theorem target_lemma : lemma_farkas_easy_weak_alternative_spec := by
  intro m n A b y x hx hA hY
  simp_rw [←hA]
  rw [dualPair]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (hx j) (hY j)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Google Operator Probability-Simplex Invariance (x, v ∈ Δ_n ⟹ α P x + (1 − α) v ∈ Δ_n) (`lemma-google-matrix-simplex-preservation`): Proves that G_α(x) = α P x + (1 − α) v maps the n-dimensional probability simplex Δ_n into itself for all α ∈ [0, 1]. -/
def lemma_google_matrix_simplex_preservation_spec : Prop :=
  ∀ (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ) (v x : Fin n → ℝ) (α : ℝ),
    0 ≤ α → α ≤ 1 →
    (∀ i j : Fin n, 0 ≤ P i j) → (∀ j : Fin n, ∑ i : Fin n, P i j = 1) →
    (∀ i : Fin n, 0 ≤ v i) → (∑ i : Fin n, v i = 1) →
    (∀ i : Fin n, 0 ≤ x i) → (∑ i : Fin n, x i = 1) →
    (∀ i : Fin n, 0 ≤ α * (∑ j : Fin n, P i j * x j) + (1 - α) * v i) ∧
    (∑ i : Fin n, (α * (∑ j : Fin n, P i j * x j) + (1 - α) * v i)) = 1

theorem target_lemma : lemma_google_matrix_simplex_preservation_spec := by
  intro n P v x a ha ha1 np cp nv sv nx sx
  constructor
  · intro i
    exact add_nonneg (mul_nonneg ha (Finset.sum_nonneg (fun j _ => mul_nonneg (np i j) (nx j)))) (mul_nonneg (sub_nonneg.mpr ha1) (nv i))
  · have h : ∑ i,∑ j,P i j*x j=1 := by rw [Finset.sum_comm]; simpa only [← Finset.sum_mul,cp,one_mul] using sx
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,h,sv]
    linarith

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

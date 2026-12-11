import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Berlekamp–Welch Cross-Solution Equality (Q₁ E₂ = Q₂ E₁ on All n Nodes Forces Q₁ E₂ = Q₂ E₁ as Polynomials) (`lemma-berlekamp-welch-cross-product-vanishing`): Both Q₁ E₂ and Q₂ E₁ have degree ≤ (k + e − 1) + e = k + 2e − 1 < n and agree at all n distinct nodes x_i (since both equal y_i E₁(x_i) E₂(x_i)), so Q₁ E₂ − Q₂ E₁ = 0 identically! -/
def lemma_berlekamp_welch_cross_product_vanishing_spec : Prop :=
  ∀ (n k e : ℕ) (x y : Fin n → ℝ) (E₁ Q₁ E₂ Q₂ : Polynomial ℝ),
    1 ≤ k → 2 * e + k ≤ n → Function.Injective x →
    E₁.natDegree ≤ e → E₂.natDegree ≤ e →
    (Q₁ = 0 ∨ Q₁.natDegree < k + e) → (Q₂ = 0 ∨ Q₂.natDegree < k + e) →
    (∀ i : Fin n, Q₁.eval (x i) = (y i) * (E₁.eval (x i))) →
    (∀ i : Fin n, Q₂.eval (x i) = (y i) * (E₂.eval (x i))) →
    Q₁ * E₂ = Q₂ * E₁

theorem target_lemma : lemma_berlekamp_welch_cross_product_vanishing_spec := by
  intro n k e x y E₁ Q₁ E₂ Q₂ hk hn hx hE₁ hE₂ hQ₁ hQ₂ h₁ h₂
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq _ _ hx
  · intro i
    simp only [Polynomial.eval_mul, h₁, h₂]
    exact mul_right_comm _ _ _
  · simp only [Fintype.card_fin, max_lt_iff]
    have deg (Q E : Polynomial ℝ) (hQ : Q = 0 ∨ Q.natDegree < k + e)
        (hE : E.natDegree ≤ e) : (Q*E).natDegree < n := by
      rcases hQ with rfl | hQ
      · simp only [zero_mul, Polynomial.natDegree_zero]
        omega
      · have := Polynomial.natDegree_mul_le (p := Q) (q := E)
        omega
    exact ⟨deg _ _ hQ₁ hE₂, deg _ _ hQ₂ hE₁⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

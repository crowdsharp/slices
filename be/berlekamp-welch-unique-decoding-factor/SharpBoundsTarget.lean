import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Reed–Solomon Unique Decoding Redundancy Factor (2e ≤ C · (n − k), Sharp Half-Distance C = 1) (`berlekamp-welch-unique-decoding-factor`):
    Exact sharp unique-decoding radius factor C = 1 in 2e <= C * (n - k) for Reed-Solomon codes. -/
def BerlekampWelchUniqueDecodingFactorBound (C : ℝ) : Prop :=
  C ≤ 1 ∧
  ∀ (n k e : ℕ) (x : Fin n → ℝ) (P₁ P₂ : Polynomial ℝ),
    1 ≤ k → k ≤ n → (2 * (e : ℝ)) ≤ C * ((n - k : ℕ) : ℝ) →
    Function.Injective x →
    (P₁ = 0 ∨ P₁.natDegree < k) → (P₂ = 0 ∨ P₂.natDegree < k) →
    (Finset.univ.filter (fun i : Fin n => P₁.eval (x i) ≠ P₂.eval (x i))).card ≤ 2 * e →
    P₁ = P₂

end SharpBounds

namespace SharpBounds
private theorem agreement {n k : ℕ} {x : Fin n → ℝ} (hx : Function.Injective x)
    {P Q : Polynomial ℝ} (hk : 1 ≤ k) (hp : P = 0 ∨ P.natDegree < k)
    (hq : Q = 0 ∨ Q.natDegree < k)
    (hc : (Finset.univ.filter fun i => P.eval (x i) ≠ Q.eval (x i)).card + k ≤ n) : P = Q := by
  classical
  let S := Finset.univ.filter fun i => P.eval (x i) = Q.eval (x i)
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq P Q (f := fun i : S => x i.val)
    (hx.comp Subtype.val_injective)
  · intro i
    exact (Finset.mem_filter.mp i.prop).2
  · rw [Fintype.card_coe]
    have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
      (fun i => P.eval (x i) = Q.eval (x i))
    change S.card + (Finset.univ.filter fun i => P.eval (x i) ≠ Q.eval (x i)).card = _ at hsum
    rw [Finset.card_univ, Fintype.card_fin] at hsum
    have hdeg (T : Polynomial ℝ) (ht : T = 0 ∨ T.natDegree < k) : T.natDegree < k := by
      rcases ht with rfl | ht
      · rw [Polynomial.natDegree_zero]
        omega
      · exact ht
    exact (max_lt (hdeg P hp) (hdeg Q hq)).trans_le (by omega)

theorem target_bound : BerlekampWelchUniqueDecodingFactorBound (1) := by
  refine ⟨le_rfl, ?_⟩
  intro n k e x P Q hk hkn he hx hp hq hd
  rw [one_mul] at he
  have hn : 2 * e ≤ n - k := by exact_mod_cast he
  exact agreement hx hk hp hq (by omega)
end SharpBounds

#print axioms SharpBounds.target_bound

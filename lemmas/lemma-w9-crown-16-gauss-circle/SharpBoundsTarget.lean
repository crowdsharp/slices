import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith


open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-crown-16-gauss-circle`) feeding `summit-gauss-circle` (Gauss Circle Problem (Lattice Points in a Disk)):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 36, Offset m = 9) -/
def w9_crown_16_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((36 : ℝ) * w i + (9 : ℝ))) * (∑ i : Fin n, ((36 : ℝ) * w i + (9 : ℝ)))

theorem target_lemma : w9_crown_16_spec := by
  intro n w lam hw
  have hp (i : Fin n) : 0 < (36:ℝ)*w i+9 := by linarith [hw i]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
  · intro i hi
    exact div_nonneg (sq_nonneg _) (hp i).le
  · exact fun i _ => (hp i).le
  · intro i hi
    rw [div_mul_cancel₀ _ (hp i).ne']

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0785-w16-fuss-cat-7-mid`) feeding `summit-w16-fuss-cat-7-mid` (7-ary Fuss–Catalan Mid-Scale Envelope Summit):
    Weighted Degree-Square Cauchy–Turán Deficit Lemma (Part Count r = 9, Multiplier m = 4) -/
def w9_s0_0785_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ),
    (∑ i : Fin n, ((9 : ℝ) * d i + (4 : ℝ))) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, ((9 : ℝ) * d i + (4 : ℝ)) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
private theorem finite_square_sum {n : ℕ} (x : Fin n → ℝ) :
    (∑ i, x i)^2 ≤ (n : ℝ)*(∑ i, (x i)^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) x
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using h

theorem target_lemma : w9_s0_0785_spec := by
  intro n d
  exact finite_square_sum _
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

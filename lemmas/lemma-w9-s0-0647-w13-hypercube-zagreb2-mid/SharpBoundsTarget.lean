import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0647-w13-hypercube-zagreb2-mid`) feeding `summit-w13-hypercube-zagreb2-mid` (Hypercube Q_d Second Zagreb Index M₂(Q_d) Mid-Scale Envelope Summit):
    Weighted Degree-Square Cauchy–Turán Deficit Lemma (Part Count r = 19, Multiplier m = 19) -/
def w9_s0_0647_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ),
    (∑ i : Fin n, ((19 : ℝ) * d i + (19 : ℝ))) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, ((19 : ℝ) * d i + (19 : ℝ)) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
private theorem finite_square_sum {n : ℕ} (x : Fin n → ℝ) :
    (∑ i, x i)^2 ≤ (n : ℝ)*(∑ i, (x i)^2) := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) x
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] using h

theorem target_lemma : w9_s0_0647_spec := by
  intro n d
  exact finite_square_sum _
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

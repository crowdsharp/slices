import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0342-w7-kbonacci-growth-rates`) feeding `summit-w7-kbonacci-growth-rates` (k-Bonacci Perron–Frobenius Growth Constants r_k → 2 Summit):
    Weighted Degree-Square Cauchy–Turán Deficit Lemma (Part Count r = 10, Multiplier m = 11) -/
def w9_s0_0342_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ),
    (∑ i : Fin n, ((10 : ℝ) * d i + (11 : ℝ))) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, ((10 : ℝ) * d i + (11 : ℝ)) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas

theorem target_lemma : w9_s0_0342_spec := by
  intro n d
  simpa [nsmul_eq_mul, mul_comm] using
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => 10 * d i + 11)
      (fun _ => (1 : ℝ)))
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

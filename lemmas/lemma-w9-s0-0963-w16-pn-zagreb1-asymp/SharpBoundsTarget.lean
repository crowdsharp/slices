import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0963-w16-pn-zagreb1-asymp`) feeding `summit-w16-pn-zagreb1-asymp` (Path Graph P_n First Zagreb Index M₁(P_n) Asymptotic Horizon Summit):
    Weighted Degree-Square Cauchy–Turán Deficit Lemma (Part Count r = 2, Multiplier m = 9) -/
def w9_s0_0963_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ),
    (∑ i : Fin n, ((2 : ℝ) * d i + (9 : ℝ))) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, ((2 : ℝ) * d i + (9 : ℝ)) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas





theorem target_lemma : w9_s0_0963_spec := by
  intro n d
  simpa [nsmul_eq_mul, mul_comm] using
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => 2 * d i + 9)
      (fun _ => (1 : ℝ)))




end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

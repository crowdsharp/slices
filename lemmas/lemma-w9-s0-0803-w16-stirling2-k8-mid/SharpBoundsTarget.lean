import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0803-w16-stirling2-k8-mid`) feeding `summit-w16-stirling2-k8-mid` (Stirling S(n, 8) Mid-Scale Envelope Summit):
    Weighted Degree-Square Cauchy–Turán Deficit Lemma (Part Count r = 27, Multiplier m = 4) -/
def w9_s0_0803_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ),
    (∑ i : Fin n, ((27 : ℝ) * d i + (4 : ℝ))) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, ((27 : ℝ) * d i + (4 : ℝ)) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas


theorem target_lemma : w9_s0_0803_spec := by
  intro n d
  simpa [nsmul_eq_mul, mul_comm] using
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => 27 * d i + 4)
      (fun _ => (1 : ℝ)))

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

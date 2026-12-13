import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0798-w16-stirling2-k6-asymp`) feeding `summit-w16-stirling2-k6-asymp` (Stirling S(n, 6) Asymptotic Horizon Summit):
    Weighted Degree-Square Cauchy–Turán Deficit Lemma (Part Count r = 22, Multiplier m = 4) -/
def w9_s0_0798_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ),
    (∑ i : Fin n, ((22 : ℝ) * d i + (4 : ℝ))) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, ((22 : ℝ) * d i + (4 : ℝ)) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w9_s0_0798_spec := by
  intro n d
  have cs (m : ℕ) (a : Fin m → ℝ) :
      (∑ i, a i) ^ 2 ≤ (m : ℝ) * ∑ i, (a i) ^ 2 := by
    simpa [mul_comm] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun _ => (1 : ℝ)))
  exact cs n (fun i => 22 * d i + 4)
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

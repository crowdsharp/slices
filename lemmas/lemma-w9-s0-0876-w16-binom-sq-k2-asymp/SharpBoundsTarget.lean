import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0876-w16-binom-sq-k2-asymp`) feeding `summit-w16-binom-sq-k2-asymp` (Weighted Binomial² (k^2) Asymptotic Horizon Summit):
    Weighted Degree-Square Cauchy–Turán Deficit Lemma (Part Count r = 26, Multiplier m = 6) -/
def w9_s0_0876_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ),
    (∑ i : Fin n, ((26 : ℝ) * d i + (6 : ℝ))) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, ((26 : ℝ) * d i + (6 : ℝ)) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w9_s0_0876_spec := by
  intro n d
  have cs (m : ℕ) (a : Fin m → ℝ) :
      (∑ i, a i) ^ 2 ≤ (m : ℝ) * ∑ i, (a i) ^ 2 := by
    simpa [mul_comm] using
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun _ => (1 : ℝ)))
  exact cs n (fun i => 26 * d i + 6)
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

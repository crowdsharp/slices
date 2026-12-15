import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0819-w16-hockey-col12-asymp`) feeding `summit-w16-hockey-col12-asymp` (Hockey-Stick Col 12 Asymptotic Horizon Summit):
    Weighted Degree-Square Cauchy–Turán Deficit Lemma (Part Count r = 6, Multiplier m = 5) -/
def w9_s0_0819_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ),
    (∑ i : Fin n, ((6 : ℝ) * d i + (5 : ℝ))) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, ((6 : ℝ) * d i + (5 : ℝ)) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas



theorem target_lemma : w9_s0_0819_spec := by
  intro n d
  simpa [nsmul_eq_mul, mul_comm] using
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin n => 6 * d i + 5)
      (fun _ => (1 : ℝ)))


end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

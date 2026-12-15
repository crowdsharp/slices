import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0153-bruck-ryser-srg-tutte`) feeding `summit-bruck-ryser-srg-tutte` (Bruck–Ryser Obstruction, Moore Graphs & Tutte Polynomials Summit):
    Weighted Degree-Square Cauchy–Turán Deficit Lemma (Part Count r = 6, Multiplier m = 6) -/
def w9_s0_0153_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ),
    (∑ i : Fin n, ((6 : ℝ) * d i + (6 : ℝ))) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, ((6 : ℝ) * d i + (6 : ℝ)) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w9_s0_0153_spec := by
  intro n d
  simpa using (sq_sum_le_card_mul_sum_sq (s := Finset.univ)
    (f := fun i : Fin n => (6:ℝ)*d i+6))
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-0320-w6-prism-spanning-trees`) feeding `summit-w6-prism-spanning-trees` (Prism Graph Spanning Trees τ(Y_n) = n(T_n(2) - 1) Summit):
    Weighted Degree-Square Cauchy–Turán Deficit Lemma (Part Count r = 25, Multiplier m = 10) -/
def w9_s0_0320_spec : Prop :=
  ∀ (n : ℕ) (d : Fin n → ℝ),
    (∑ i : Fin n, ((25 : ℝ) * d i + (10 : ℝ))) ^ 2 ≤
      (n : ℝ) * (∑ i : Fin n, ((25 : ℝ) * d i + (10 : ℝ)) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas

theorem target_lemma : w9_s0_0320_spec := by
  intro n d
  simpa [nsmul_eq_mul, mul_comm] using
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin n => (25 : ℝ)*d i+10) (fun _ => (1 : ℝ)))
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

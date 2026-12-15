import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-1175-w7-popoviciu-convexity-inequality`) feeding `summit-w7-popoviciu-convexity-inequality` (Popoviciu's Three-Point Convexity Inequality (f(x)+f(y)+f(z)+3f((x+y+z)/3) ≥ 2∑f((x+y)/2))):
    Weighted Hilbert–Sobolev Parallelogram & Energy Splitting Lemma (Weights (29, 14)) -/
def w9_s0_1175_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    (∑ i : Fin d, (((29 : ℝ) * u i + (14 : ℝ) * v i) ^ 2 + ((29 : ℝ) * u i - (14 : ℝ) * v i) ^ 2)) =
      2 * (∑ i : Fin d, ((841 : ℝ) * (u i) ^ 2 + (196 : ℝ) * (v i) ^ 2))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w9_s0_1175_spec := by
  intro d u v
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

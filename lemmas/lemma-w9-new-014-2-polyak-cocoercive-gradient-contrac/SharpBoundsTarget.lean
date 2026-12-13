import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-new-014-2-polyak-cocoercive-gradient-contrac`) feeding `summit-w9-polyak-cocoercive-gradient-contraction-cond-5` (Polyak–Nesterov All-Dimension Co-Coercive Gradient Contraction Theorem (Condition Ratio L/μ = 5)):
    Euclidean Bregman Three-Point & Strong-Convexity Polarization Identity (Modulus μ = 10/19) -/
def w9_new_014_2_spec : Prop :=
  ∀ (d : ℕ) (x y z : Fin d → ℝ),
    ((10 : ℝ) / (19 : ℝ)) * ((∑ i : Fin d, (x i - z i) ^ 2) - (∑ i : Fin d, (x i - y i) ^ 2) - (∑ i : Fin d, (y i - z i) ^ 2)) =
      ((20 : ℝ) / (19 : ℝ)) * (∑ i : Fin d, (x i - y i) * (y i - z i))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w9_new_014_2_spec := by
  intro d x y z
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

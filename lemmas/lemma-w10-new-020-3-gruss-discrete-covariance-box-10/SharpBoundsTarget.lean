import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-new-020-3-gruss-discrete-covariance-box-10`) feeding `summit-w10-gruss-discrete-covariance-box-10-12` (Grüss All-n Discrete Covariance Theorem on Box [0, 10] × [0, 12]):
    Mixture-Distribution Convex Quadratic Energy Decomposition (Weights (3, 17)) -/
def w10_new_020_3_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    ((20 : ℝ)) * ((3 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (17 : ℝ) * (∑ i : Fin d, (v i) ^ 2)) -
      (∑ i : Fin d, ((3 : ℝ) * u i + (17 : ℝ) * v i) ^ 2) =
      (51 : ℝ) * (∑ i : Fin d, (u i - v i) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w10_new_020_3_spec := by
  intro d u v
  calc
    _ = ∑ i : Fin d, (20 * (3 * (u i)^2 + 17 * (v i)^2) - (3*u i+17*v i)^2) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, mul_add]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

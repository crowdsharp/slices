import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-new-014-3-gruss-discrete-covariance-box-4-`) feeding `summit-w10-gruss-discrete-covariance-box-4-6` (Grüss All-n Discrete Covariance Theorem on Box [0, 4] × [0, 6]):
    Mixture-Distribution Convex Quadratic Energy Decomposition (Weights (26, 16)) -/
def w10_new_014_3_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    ((42 : ℝ)) * ((26 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (16 : ℝ) * (∑ i : Fin d, (v i) ^ 2)) -
      (∑ i : Fin d, ((26 : ℝ) * u i + (16 : ℝ) * v i) ^ 2) =
      (416 : ℝ) * (∑ i : Fin d, (u i - v i) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w10_new_014_3_spec := by
  intro d u v
  calc
    _ = ∑ i : Fin d, (42 * (26 * (u i)^2 + 16 * (v i)^2) - (26*u i+16*v i)^2) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, mul_add]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

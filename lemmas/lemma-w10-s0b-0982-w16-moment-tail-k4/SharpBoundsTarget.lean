import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0982-w16-moment-tail-k4`) feeding `summit-w16-moment-tail-k4` (Fourth-Moment Concentration Tail 1/(1 + k⁴) Positivity & Unit-Ceiling Summit):
    Mixture-Distribution Convex Quadratic Energy Decomposition (Weights (40, 2)) -/
def w10_s0b_0982_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    ((42 : ℝ)) * ((40 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (2 : ℝ) * (∑ i : Fin d, (v i) ^ 2)) -
      (∑ i : Fin d, ((40 : ℝ) * u i + (2 : ℝ) * v i) ^ 2) =
      (80 : ℝ) * (∑ i : Fin d, (u i - v i) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w10_s0b_0982_spec := by
  intro d u v
  calc
    _ = ∑ i : Fin d, (42 * (40 * (u i)^2 + 2 * (v i)^2) - (40*u i+2*v i)^2) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, mul_add]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

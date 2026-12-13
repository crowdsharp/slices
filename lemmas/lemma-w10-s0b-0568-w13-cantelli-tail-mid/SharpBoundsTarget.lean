import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0568-w13-cantelli-tail-mid`) feeding `summit-w13-cantelli-tail-mid` (Cantelli Tail Bounds Mid-Scale Envelope Summit):
    Mixture-Distribution Convex Quadratic Energy Decomposition (Weights (36, 15)) -/
def w10_s0b_0568_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    ((51 : ℝ)) * ((36 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (15 : ℝ) * (∑ i : Fin d, (v i) ^ 2)) -
      (∑ i : Fin d, ((36 : ℝ) * u i + (15 : ℝ) * v i) ^ 2) =
      (540 : ℝ) * (∑ i : Fin d, (u i - v i) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w10_s0b_0568_spec := by
  intro d u v
  calc
    _ = ∑ i : Fin d, (51 * (36 * (u i)^2 + 15 * (v i)^2) - (36*u i+15*v i)^2) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, mul_add]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

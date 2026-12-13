import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0974-w16-cantelli-c3-asymp`) feeding `summit-w16-cantelli-c3-asymp` (Scaled Cantelli Tail 1/(1 + 3k²) Asymptotic Horizon Summit):
    Mixture-Distribution Convex Quadratic Energy Decomposition (Weights (32, 2)) -/
def w10_s0b_0974_spec : Prop :=
  ∀ (d : ℕ) (u v : Fin d → ℝ),
    ((34 : ℝ)) * ((32 : ℝ) * (∑ i : Fin d, (u i) ^ 2) + (2 : ℝ) * (∑ i : Fin d, (v i) ^ 2)) -
      (∑ i : Fin d, ((32 : ℝ) * u i + (2 : ℝ) * v i) ^ 2) =
      (64 : ℝ) * (∑ i : Fin d, (u i - v i) ^ 2)

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas

theorem target_lemma : w10_s0b_0974_spec := by
  intro d u v
  calc
    _ = ∑ i : Fin d, (34*(32*(u i)^2+2*(v i)^2)-(32*u i+2*v i)^2) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum, mul_add]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

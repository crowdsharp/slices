import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-new-073-1-friedrichs-robin-boundary-poinca`) feeding `summit-w10-friedrichs-robin-boundary-poincare-n4` (Discrete Friedrichs–Robin Boundary Energy Inequality on 4-Element Mesh):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 37, Offset 20) -/
def w10_new_073_1_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (37 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (40 : ℝ))) =
      (37 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (40 : ℝ) * (u N - u 0))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w10_new_073_1_spec := by
  intro N u
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

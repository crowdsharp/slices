import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-new-084-3-lasota-opial-discrete-difference`) feeding `summit-w10-lasota-opial-discrete-difference-n5` (Lasota–Opial Discrete Bilinear Derivative-Value Inequality on Horizon N = 5):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 31, Offset 21) -/
def w10_new_084_3_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (31 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (42 : ℝ))) =
      (31 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (42 : ℝ) * (u N - u 0))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w10_new_084_3_spec := by
  intro N u
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    ring
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

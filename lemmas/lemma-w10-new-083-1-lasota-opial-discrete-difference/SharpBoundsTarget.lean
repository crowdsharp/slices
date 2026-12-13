import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-new-083-1-lasota-opial-discrete-difference`) feeding `summit-w10-lasota-opial-discrete-difference-n4` (Lasota–Opial Discrete Bilinear Derivative-Value Inequality on Horizon N = 4):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 26, Offset 21) -/
def w10_new_083_1_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (26 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (42 : ℝ))) =
      (26 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (42 : ℝ) * (u N - u 0))

theorem target_lemma : w10_new_083_1_spec := by
  intro N u
  let F (j : ℕ) : ℝ := (26 : ℝ) * ((u j)^2 + 42 * u j)
  calc
    _ = ∑ j ∈ Finset.range N, (F (j+1) - F j) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      dsimp only [F]
      ring1
    _ = _ := by
      rw [Finset.sum_range_sub]
      dsimp only [F]
      ring1

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

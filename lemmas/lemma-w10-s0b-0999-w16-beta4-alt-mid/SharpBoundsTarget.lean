import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-s0b-0999-w16-beta4-alt-mid`) feeding `summit-w16-beta4-alt-mid` (Dirichlet Beta β(4) Partial Sums Mid-Scale Envelope Summit):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 16, Offset 3) -/
def w10_s0b_0999_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (16 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (6 : ℝ))) =
      (16 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (6 : ℝ) * (u N - u 0))

theorem target_lemma : w10_s0b_0999_spec := by
  intro N u
  let F (j : ℕ) : ℝ := (16 : ℝ) * ((u j)^2 + 6 * u j)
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

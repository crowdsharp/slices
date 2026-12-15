import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-new-050-2-bonami-two-point-l4-envelope-9-1`) feeding `summit-w10-bonami-two-point-l4-envelope-9-10` (Bonami–Beckner Exact Two-Point Boolean L²→L⁴ Noise Envelope at ρ = 9/10):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 10, Offset 19) -/
def w10_new_050_2_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (10 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (38 : ℝ))) =
      (10 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (38 : ℝ) * (u N - u 0))

theorem target_lemma : w10_new_050_2_spec := by
  intro N u
  let F (j : ℕ) : ℝ := (10 : ℝ) * ((u j)^2 + 38 * u j)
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

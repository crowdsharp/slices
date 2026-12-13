import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w10_new_109_1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w10_new_109_1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-new-109-1-crouzeix-numerical-range-1-plus-`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-new-109-1-crouzeix-numerical-range-1-plus- (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w10-new-109-1-crouzeix-numerical-range-1-plus-`) feeding `summit-w10-crouzeix-numerical-range-1-plus-sqrt2-frontier` (Crouzeix's Conjecture ‖p(A)‖ ≤ 2 sup_{W(A)} |p(z)| (1 + √2 → 2) Constant Frontier):
    Discrete Energy Difference-of-Squares Telescoping Lemma (Scale 22, Offset 23) -/
def w10_new_109_1_spec : Prop :=
  ∀ (N : ℕ) (u : ℕ → ℝ),
    (∑ j ∈ Finset.range N, (22 : ℝ) * (u (j + 1) - u j) * (u (j + 1) + u j + (46 : ℝ))) =
      (22 : ℝ) * ((u N) ^ 2 - (u 0) ^ 2 + (46 : ℝ) * (u N - u 0))

theorem target_lemma : w10_new_109_1_spec := by
  intro N u
  let F (j : ℕ) : ℝ := (22 : ℝ) * ((u j)^2 + 46 * u j)
  calc
    _ = ∑ j ∈ Finset.range N, (F (j+1) - F j) := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [F]
      ring
    _ = _ := by
      rw [Finset.sum_range_sub]
      dsimp only [F]
      ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

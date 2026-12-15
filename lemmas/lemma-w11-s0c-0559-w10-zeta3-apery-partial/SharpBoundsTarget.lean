import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0559_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0559_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0559-w10-zeta3-apery-partial`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0559-w10-zeta3-apery-partial/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0559-w10-zeta3-apery-partial`) feeding `summit-w10-zeta3-apery-partial` (Apéry Constant ζ(3) = ∑ 1/n³ Partial Sums Summit):
    Discrete Abel Summation-by-Parts & Partial-Sum Telescoping Identity (Stride κ = 44, Base m = 14) -/
def w11_s0c_0559_spec : Prop :=
  ∀ (N : ℕ) (A B : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((44 : ℝ) * ((A (j + 1) - A j) * B (j + 1) + A j * (B (j + 1) - B j)) + (14 : ℝ) * (A (j + 1) - A j))) =
      (44 : ℝ) * (A N * B N - A 0 * B 0) + (14 : ℝ) * (A N - A 0)

theorem target_lemma : w11_s0c_0559_spec := by
  intro N A B
  let F (j : ℕ) : ℝ := 44 * (A j * B j) + 14 * A j
  calc
    _ = ∑ j ∈ Finset.range N, (F (j + 1) - F j) := by
      apply Finset.sum_congr rfl
      intro j _
      dsimp only [F]
      ring
    _ = F N - F 0 := Finset.sum_range_sub F N
    _ = _ := by dsimp only [F]; ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

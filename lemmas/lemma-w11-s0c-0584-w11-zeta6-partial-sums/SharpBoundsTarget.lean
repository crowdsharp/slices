import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0584_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0584_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0584-w11-zeta6-partial-sums`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0584-w11-zeta6-partial-sums/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0584-w11-zeta6-partial-sums`) feeding `summit-w11-zeta6-partial-sums` (Riemann Zeta ζ(6) = ∑ 1/n⁶ → π⁶/945 Partial Sums Summit):
    Discrete Abel Summation-by-Parts & Partial-Sum Telescoping Identity (Stride κ = 26, Base m = 15) -/
def w11_s0c_0584_spec : Prop :=
  ∀ (N : ℕ) (A B : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((26 : ℝ) * ((A (j + 1) - A j) * B (j + 1) + A j * (B (j + 1) - B j)) + (15 : ℝ) * (A (j + 1) - A j))) =
      (26 : ℝ) * (A N * B N - A 0 * B 0) + (15 : ℝ) * (A N - A 0)

theorem target_lemma : w11_s0c_0584_spec := by
  intro N A B
  let F (j : ℕ) : ℝ := 26 * (A j * B j) + 15 * A j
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

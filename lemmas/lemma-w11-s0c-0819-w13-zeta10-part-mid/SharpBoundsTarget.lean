import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0819_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0819_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0819-w13-zeta10-part-mid`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0819-w13-zeta10-part-mid/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0819-w13-zeta10-part-mid`) feeding `summit-w13-zeta10-part-mid` (Riemann Zeta ζ(10) Partial Sums Mid-Scale Envelope Summit):
    Discrete Abel Summation-by-Parts & Partial-Sum Telescoping Identity (Stride κ = 3, Base m = 21) -/
def w11_s0c_0819_spec : Prop :=
  ∀ (N : ℕ) (A B : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((3 : ℝ) * ((A (j + 1) - A j) * B (j + 1) + A j * (B (j + 1) - B j)) + (21 : ℝ) * (A (j + 1) - A j))) =
      (3 : ℝ) * (A N * B N - A 0 * B 0) + (21 : ℝ) * (A N - A 0)

theorem target_lemma : w11_s0c_0819_spec := by
  intro N A B
  let F (j : ℕ) : ℝ := 3 * (A j * B j) + 21 * A j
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

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0167_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0167_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0167-singmaster-conjecture`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0167-singmaster-conjecture/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0167-singmaster-conjecture`) feeding `summit-singmaster-conjecture` (Singmaster's Conjecture (Bounded Multiplicity in Pascal's Triangle)):
    Discrete Abel Summation-by-Parts & Partial-Sum Telescoping Identity (Stride κ = 39, Base m = 5) -/
def w11_s0c_0167_spec : Prop :=
  ∀ (N : ℕ) (A B : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((39 : ℝ) * ((A (j + 1) - A j) * B (j + 1) + A j * (B (j + 1) - B j)) + (5 : ℝ) * (A (j + 1) - A j))) =
      (39 : ℝ) * (A N * B N - A 0 * B 0) + (5 : ℝ) * (A N - A 0)

theorem target_lemma : w11_s0c_0167_spec := by
  intro N A B
  let F (j : ℕ) : ℝ := 39 * (A j * B j) + 5 * A j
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

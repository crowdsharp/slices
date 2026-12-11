import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_1214_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_1214_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-1214-erdos-selfridge-covering`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-1214-erdos-selfridge-covering/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-1214-erdos-selfridge-covering`) feeding `summit-erdos-selfridge-covering` (Erdős–Selfridge Odd Covering Systems Conjecture (Erdős #7)):
    Discrete Abel Summation-by-Parts & Partial-Sum Telescoping Identity (Stride κ = 11, Base m = 30) -/
def w11_s0c_1214_spec : Prop :=
  ∀ (N : ℕ) (A B : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((11 : ℝ) * ((A (j + 1) - A j) * B (j + 1) + A j * (B (j + 1) - B j)) + (30 : ℝ) * (A (j + 1) - A j))) =
      (11 : ℝ) * (A N * B N - A 0 * B 0) + (30 : ℝ) * (A N - A 0)

theorem target_lemma : w11_s0c_1214_spec := by
  intro N A B
  let F (j : ℕ) : ℝ := 11 * (A j * B j) + 30 * A j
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

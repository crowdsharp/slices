import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0514_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0514_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0514-w8-prime-omega-summatory`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0514-w8-prime-omega-summatory/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0514-w8-prime-omega-summatory`) feeding `summit-w8-prime-omega-summatory` (Summatory Distinct Prime Divisors ∑_{n≤N} ω(n) ~ N ln ln N Summit):
    Discrete Abel Summation-by-Parts & Partial-Sum Telescoping Identity (Stride κ = 42, Base m = 13) -/
def w11_s0c_0514_spec : Prop :=
  ∀ (N : ℕ) (A B : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((42 : ℝ) * ((A (j + 1) - A j) * B (j + 1) + A j * (B (j + 1) - B j)) + (13 : ℝ) * (A (j + 1) - A j))) =
      (42 : ℝ) * (A N * B N - A 0 * B 0) + (13 : ℝ) * (A N - A 0)

theorem target_lemma : w11_s0c_0514_spec := by
  intro N A B
  let F (j : ℕ) : ℝ := 42 * (A j * B j) + 13 * A j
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

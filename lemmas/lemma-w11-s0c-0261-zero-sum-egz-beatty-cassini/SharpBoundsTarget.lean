import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0261_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0261_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0261-zero-sum-egz-beatty-cassini`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0261-zero-sum-egz-beatty-cassini/ (exclude .lake/) -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0261-zero-sum-egz-beatty-cassini`) feeding `summit-zero-sum-egz-beatty-cassini` (Zero-Sum Combinatorics, Beatty Spectra & Fibonacci Identities Summit):
    Discrete Abel Summation-by-Parts & Partial-Sum Telescoping Identity (Stride κ = 4, Base m = 8) -/
def w11_s0c_0261_spec : Prop :=
  ∀ (N : ℕ) (A B : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((4 : ℝ) * ((A (j + 1) - A j) * B (j + 1) + A j * (B (j + 1) - B j)) + (8 : ℝ) * (A (j + 1) - A j))) =
      (4 : ℝ) * (A N * B N - A 0 * B 0) + (8 : ℝ) * (A N - A 0)

theorem target_lemma : w11_s0c_0261_spec := by
  intro N A B
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

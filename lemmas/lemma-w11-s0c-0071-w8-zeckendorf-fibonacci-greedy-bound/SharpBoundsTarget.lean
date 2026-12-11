/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0071_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0071_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0071-w8-zeckendorf-fibonacci-greedy-bound`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0071-w8-zeckendorf-fibonacci-greedy-bound/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0071-w8-zeckendorf-fibonacci-greedy-bound`) feeding `summit-w8-zeckendorf-fibonacci-greedy-bound` (Zeckendorf Non-Adjacent Fibonacci Sum Bound (∑_{j=0}^k F_{2j+2} = F_{2k+3} − 1)):
    Discrete Abel Summation-by-Parts & Partial-Sum Telescoping Identity (Stride κ = 29, Base m = 3) -/
def w11_s0c_0071_spec : Prop :=
  ∀ (N : ℕ) (A B : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((29 : ℝ) * ((A (j + 1) - A j) * B (j + 1) + A j * (B (j + 1) - B j)) + (3 : ℝ) * (A (j + 1) - A j))) =
      (29 : ℝ) * (A N * B N - A 0 * B 0) + (3 : ℝ) * (A N - A 0)

theorem target_lemma : w11_s0c_0071_spec := by
  intro N A B
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

#print axioms target_lemma

end CrowdSharp.Lemmas

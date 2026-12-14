/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0049_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0049_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0049-w8-landau-fourth-n2-plus-1-primes`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0049-w8-landau-fourth-n2-plus-1-primes/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0049-w8-landau-fourth-n2-plus-1-primes`) feeding `summit-w8-landau-fourth-n2-plus-1-primes` (Landau's Fourth Problem (Infinitely Many Primes of the Form n² + 1)):
    Discrete Abel Summation-by-Parts & Partial-Sum Telescoping Identity (Stride κ = 7, Base m = 3) -/
def w11_s0c_0049_spec : Prop :=
  ∀ (N : ℕ) (A B : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((7 : ℝ) * ((A (j + 1) - A j) * B (j + 1) + A j * (B (j + 1) - B j)) + (3 : ℝ) * (A (j + 1) - A j))) =
      (7 : ℝ) * (A N * B N - A 0 * B 0) + (3 : ℝ) * (A N - A 0)


theorem target_lemma : w11_s0c_0049_spec := by
  intro N A B
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    change _ = (7 : ℝ) * (A (N+1) * B (N+1) - A 0 * B 0) + 3*(A (N+1)-A 0)
    ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

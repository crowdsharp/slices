/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w11_s0c_0014_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w11_s0c_0014_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-s0c-0014-w7-d-ocagne-fibonacci-identity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-s0c-0014-w7-d-ocagne-fibonacci-identity/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w11-s0c-0014-w7-d-ocagne-fibonacci-identity`) feeding `summit-w7-d-ocagne-fibonacci-identity` (d'Ocagne's Fibonacci Identity (F_m F_{n+1} − F_{m+1} F_n = (−1)^n F_{m−n})):
    Discrete Abel Summation-by-Parts & Partial-Sum Telescoping Identity (Stride κ = 15, Base m = 2) -/
def w11_s0c_0014_spec : Prop :=
  ∀ (N : ℕ) (A B : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((15 : ℝ) * ((A (j + 1) - A j) * B (j + 1) + A j * (B (j + 1) - B j)) + (2 : ℝ) * (A (j + 1) - A j))) =
      (15 : ℝ) * (A N * B N - A 0 * B 0) + (2 : ℝ) * (A N - A 0)

theorem target_lemma : w11_s0c_0014_spec := by
  intro N A B
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

#print axioms target_lemma

end CrowdSharp.Lemmas

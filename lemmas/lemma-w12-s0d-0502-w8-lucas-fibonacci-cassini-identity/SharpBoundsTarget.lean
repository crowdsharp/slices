/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0502_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0502_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0502-w8-lucas-fibonacci-cassini-identity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0502-w8-lucas-fibonacci-cassini-identity/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0502-w8-lucas-fibonacci-cassini-identity`) feeding `summit-w8-lucas-fibonacci-cassini-identity` (Cassini's Determinant Identity for Fibonacci Numbers (F_{n+1} F_{n−1} − F_n² = (−1)^n)):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (11, 14)) -/
def w12_s0d_0502_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((11 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (14 : ℝ) * (f (j + 1) - f j))) =
      (11 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (14 : ℝ) * (f N - f 0)

theorem target_lemma : w12_s0d_0502_spec := by
  intro N u
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

#print axioms target_lemma

end CrowdSharp.Lemmas

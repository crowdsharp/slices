/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0437_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0437_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0437-w7-brahmagupta-fibonacci-two-square`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0437-w7-brahmagupta-fibonacci-two-square/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0437-w7-brahmagupta-fibonacci-two-square`) feeding `summit-w7-brahmagupta-fibonacci-two-square` (Brahmagupta–Fibonacci Two-Square Identity ((a² + b²)(c² + d²) = (ac − bd)² + (ad + bc)²)):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (28, 12)) -/
def w12_s0d_0437_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((28 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (12 : ℝ) * (f (j + 1) - f j))) =
      (28 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (12 : ℝ) * (f N - f 0)

theorem target_lemma : w12_s0d_0437_spec := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
      intros
      rw [Finset.sum_range_succ, ih]
      ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

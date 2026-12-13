/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0050_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0050_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0050-aaronson-ambainis-low-degree-influen`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0050-aaronson-ambainis-low-degree-influen/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/- @donor: weighted-second-difference-boundary | Exact telescoping formula for a combination of first and second discrete differences. -/
section CrowdSharpDonor

theorem weighted_second_difference_boundary (N : ℕ) (f : ℕ → ℝ) (a b : ℝ) :
    (∑ j ∈ Finset.range N, (a * (f (j+2) - 2*f (j+1) + f j) + b * (f (j+1)-f j))) =
      a * ((f (N+1)-f N) - (f 1-f 0)) + b * (f N-f 0) := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_range_succ, ih]; ring

example (N : ℕ) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.range N, (f (j+2) - 2*f (j+1) + f j)) =
      (f (N+1)-f N) - (f 1-f 0) := by
  simpa using weighted_second_difference_boundary N f 1 0

end CrowdSharpDonor
/- @end_donor -/

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0050-aaronson-ambainis-low-degree-influen`) feeding `summit-aaronson-ambainis-low-degree-influence-2026` (Aaronson–Ambainis Low-Degree Boolean Polynomial Variable-Influence Theorem (2026 Resolution)):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (10, 3)) -/
def w12_s0d_0050_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((10 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (3 : ℝ) * (f (j + 1) - f j))) =
      (10 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (3 : ℝ) * (f N - f 0)

theorem target_lemma : w12_s0d_0050_spec :=
  fun N f => weighted_second_difference_boundary N f 10 3

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

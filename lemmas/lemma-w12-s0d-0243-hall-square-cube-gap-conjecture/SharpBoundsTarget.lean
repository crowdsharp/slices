/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0243_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0243_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0243-hall-square-cube-gap-conjecture`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0243-hall-square-cube-gap-conjecture/ (exclude .lake/) -/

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

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0243-hall-square-cube-gap-conjecture`) feeding `summit-hall-square-cube-gap-conjecture` (Weak Hall's Square–Cube Gap Conjecture (|x³ − y²| ≥ c_ε · x^{1/2 − ε} for x³ ≠ y²)):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (39, 7)) -/
def w12_s0d_0243_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((39 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (7 : ℝ) * (f (j + 1) - f j))) =
      (39 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (7 : ℝ) * (f N - f 0)

theorem target_lemma : w12_s0d_0243_spec := by
  intro N f
  exact weighted_second_difference_boundary N f 39 7

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

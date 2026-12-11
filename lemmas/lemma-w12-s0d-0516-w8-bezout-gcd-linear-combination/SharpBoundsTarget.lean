/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0516_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0516_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0516-w8-bezout-gcd-linear-combination`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0516-w8-bezout-gcd-linear-combination/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0516-w8-bezout-gcd-linear-combination`) feeding `summit-w8-bezout-gcd-linear-combination` (Bézout's Identity for Integers (∃ x y : ℤ, a x + b y = gcd(a, b))):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (25, 14)) -/
def w12_s0d_0516_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((25 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (14 : ℝ) * (f (j + 1) - f j))) =
      (25 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (14 : ℝ) * (f N - f 0)

theorem target_lemma : w12_s0d_0516_spec := by
  intro N f
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

#print axioms target_lemma

end CrowdSharp.Lemmas

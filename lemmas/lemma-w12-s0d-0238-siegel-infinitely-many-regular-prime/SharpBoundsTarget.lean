/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0238_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0238_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0238-siegel-infinitely-many-regular-prime`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0238-siegel-infinitely-many-regular-prime/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0238-siegel-infinitely-many-regular-prime`) feeding `summit-siegel-infinitely-many-regular-primes` (Siegel's Infinitude of Kummer-Regular Primes Conjecture):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (34, 7)) -/
def w12_s0d_0238_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((34 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (7 : ℝ) * (f (j + 1) - f j))) =
      (34 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (7 : ℝ) * (f N - f 0)

theorem target_lemma : w12_s0d_0238_spec := by
  intro N f
  induction N with
  | zero => simp
  | succ N h =>
    rw [Finset.sum_range_succ, h]
    ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0273_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0273_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0273-euclid-mullin-all-primes-surjectivit`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0273-euclid-mullin-all-primes-surjectivit/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0273-euclid-mullin-all-primes-surjectivit`) feeding `summit-euclid-mullin-all-primes-surjectivity` (Euclid–Mullin Sequence Prime Surjectivity Conjecture (Every Prime Appears in a₁ = 2, a_{n+1} = lpf(1 + ∏_{i≤n} a_i))):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (28, 8)) -/
def w12_s0d_0273_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((28 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (8 : ℝ) * (f (j + 1) - f j))) =
      (28 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (8 : ℝ) * (f N - f 0)

theorem target_lemma : w12_s0d_0273_spec := by
  intro N f
  induction N with
  | zero => simp
  | succ N h =>
    rw [Finset.sum_range_succ, h]
    ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

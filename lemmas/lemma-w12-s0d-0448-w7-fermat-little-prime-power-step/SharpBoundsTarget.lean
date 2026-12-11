/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.w12_s0d_0448_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : w12_s0d_0448_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-s0d-0448-w7-fermat-little-prime-power-step`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-s0d-0448-w7-fermat-little-prime-power-step/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w12-s0d-0448-w7-fermat-little-prime-power-step`) feeding `summit-w7-fermat-little-prime-power-step` (Fermat's Little Theorem & Freshman's Dream ((a + b)^p ≡ a^p + b^p mod p for All Primes p)):
    Discrete Second-Order Difference Boundary Telescoping Identity (Weights (39, 12)) -/
def w12_s0d_0448_spec : Prop :=
  ∀ (N : ℕ) (f : ℕ → ℝ),
    (∑ j ∈ Finset.range N, ((39 : ℝ) * (f (j + 2) - (2 : ℝ) * f (j + 1) + f j) + (12 : ℝ) * (f (j + 1) - f j))) =
      (39 : ℝ) * ((f (N + 1) - f N) - (f 1 - f 0)) + (12 : ℝ) * (f N - f 0)

theorem target_lemma : w12_s0d_0448_spec := by
  intro N f
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

#print axioms target_lemma

end CrowdSharp.Lemmas

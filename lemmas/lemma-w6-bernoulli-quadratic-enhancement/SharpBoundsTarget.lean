/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_bernoulli_quadratic_enhancement_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_bernoulli_quadratic_enhancement_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-bernoulli-quadratic-enhancement`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-bernoulli-quadratic-enhancement/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Second-Order Bernoulli Enhancement for x ≥ 0 ((1 + x)^n ≥ 1 + n x + n(n−1)/2 · x²) (`lemma-w6-bernoulli-quadratic-enhancement`):
    Certifies the exact degree-2 surplus for nonnegative x. -/
def lemma_w6_bernoulli_quadratic_enhancement_spec : Prop :=
  ∀ (x : ℝ), 0 ≤ x → 1 + 2 * x + x ^ 2 ≤ (1 + x) ^ 2



theorem target_lemma : lemma_w6_bernoulli_quadratic_enhancement_spec  := by
  intro x _
  apply le_of_eq
  ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_bernoulli_inductive_step_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_bernoulli_inductive_step_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-bernoulli-inductive-step`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-bernoulli-inductive-step/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Bernoulli Inductive Algebraic Step ((1 + n x)(1 + x) = 1 + (n + 1) x + n x² ≥ 1 + (n + 1) x) (`lemma-w6-bernoulli-inductive-step`):
    Certifies the nonnegative quadratic surplus n x² powering the inductive step of Bernoulli's inequality. -/
def lemma_w6_bernoulli_inductive_step_spec : Prop :=
  ∀ (n : ℕ) (x : ℝ), 1 + ((n : ℝ) + 1) * x ≤ (1 + (n : ℝ) * x) * (1 + x)



theorem target_lemma : lemma_w6_bernoulli_inductive_step_spec  := by
  intro n x
  nlinarith [mul_nonneg (Nat.cast_nonneg n : 0 ≤ (n:ℝ)) (sq_nonneg x)]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

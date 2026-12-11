/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w8_bernoulli_inductive_step_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w8_bernoulli_inductive_step_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w8-bernoulli-inductive-step`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w8-bernoulli-inductive-step/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Bernoulli Inductive Step ((1 + n x)(1 + x) = 1 + (n + 1)x + n x² ≥ 1 + (n + 1)x) (`lemma-w8-bernoulli-inductive-step`):
    Certifies the non-negative quadratic excess n x² driving Bernoulli's induction. -/
def lemma_w8_bernoulli_inductive_step_spec : Prop :=
  ∀ (x : ℝ) (n : ℕ), 1 + ((n : ℝ) + 1) * x ≤ (1 + (n : ℝ) * x) * (1 + x)

theorem target_lemma : lemma_w8_bernoulli_inductive_step_spec := by
  intro x n
  calc
    1 + ((n : ℝ) + 1) * x ≤ (1 + ((n : ℝ) + 1) * x) + (n : ℝ) * x ^ 2 :=
      le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg x))
    _ = _ := by ring

#print axioms target_lemma

end CrowdSharp.Lemmas

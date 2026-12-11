/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_cassini_step_sign_flip_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_cassini_step_sign_flip_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-cassini-step-sign-flip`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-cassini-step-sign-flip/ (exclude .lake/) -/

import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Cassini Step Sign-Flip Algebraic Identity ((b + a) · a − b² = −(b · c − a²) when b = a + c) (`lemma-cassini-step-sign-flip`): Proves the one-line ring identity F_{n+2} F_n − F_{n+1}² = −(F_{n+1} F_{n−1} − F_n²) whenever F_{n+2} = F_{n+1} + F_n and F_{n+1} = F_n + F_{n−1}. -/
def lemma_cassini_step_sign_flip_spec : Prop :=
  ∀ (fm1 f0 f1 f2 : ℤ),
    f1 = f0 + fm1 → f2 = f1 + f0 →
    f2 * f0 - f1 ^ 2 = -(f1 * fm1 - f0 ^ 2)


theorem target_lemma : lemma_cassini_step_sign_flip_spec := by
  intro fm1 f0 f1 f2 h₁ h₂
  rw [h₂, h₁]
  ring

#print axioms target_lemma

end CrowdSharp.Lemmas

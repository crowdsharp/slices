/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_pell_brahmagupta_composition_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_pell_brahmagupta_composition_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-pell-brahmagupta-composition`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-pell-brahmagupta-composition/ (exclude .lake/) -/

import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Brahmagupta–Fibonacci Pell Composition: (x₁² - D y₁²)(x₂² - D y₂²) = (x₁x₂ + D y₁y₂)² - D(x₁y₂ + y₁x₂)² -/
noncomputable def lemma_pell_brahmagupta_composition_spec : Prop :=
  ∀ D x1 y1 x2 y2 : ℤ,
    (x1 ^ 2 - D * y1 ^ 2) * (x2 ^ 2 - D * y2 ^ 2) =
      (x1 * x2 + D * y1 * y2) ^ 2 - D * (x1 * y2 + y1 * x2) ^ 2

theorem target_lemma : lemma_pell_brahmagupta_composition_spec := by
  intro D x₁ y₁ x₂ y₂
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

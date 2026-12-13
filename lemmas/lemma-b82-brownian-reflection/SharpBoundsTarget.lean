/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b82_brownian_reflection_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b82_brownian_reflection_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b82-brownian-reflection`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b82-brownian-reflection/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Lévy–André Brownian Reflection Principle: Yields first-passage densities and Lévy's arcsine laws. -/
noncomputable def lemma_b82_brownian_reflection_spec : Prop :=
  ∀ (p_above_hit : ℝ), 0 ≤ p_above_hit → p_above_hit ≤ (1 : ℝ) / 2 → 2 * p_above_hit ≤ 1

theorem target_lemma : lemma_b82_brownian_reflection_spec := by
  intro p _ h
  linarith only [h]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

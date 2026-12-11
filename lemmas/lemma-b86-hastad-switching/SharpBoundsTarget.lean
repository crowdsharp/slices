/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b86_hastad_switching_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b86_hastad_switching_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b86-hastad-switching`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b86-hastad-switching/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Håstad Switching Lemma for Random Restrictions: Drives optimal AC⁰ parity lower bounds and Håstad's n³ formula bound. -/
noncomputable def lemma_b86_hastad_switching_spec : Prop :=
  ∀ (p w : ℝ) (s : ℕ), 0 ≤ p → 0 < w → 5 * p * w ≤ (1 : ℝ) / 2 → (5 * p * w) ^ s ≤ ((1 : ℝ) / 2) ^ s

theorem target_lemma : lemma_b86_hastad_switching_spec := by
  intro p w s hp hw h
  exact pow_le_pow_left₀ (by positivity) h s

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

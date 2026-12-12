/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_ford_circle_algebra_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_ford_circle_algebra_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-ford-circle-algebra`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-ford-circle-algebra/ (exclude .lake/) -/

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Ford Circle Tangency Algebra: (1/(bd))² + (1/(2d²) - 1/(2b²))² = (1/(2d²) + 1/(2b²))² -/
noncomputable def lemma_ford_circle_algebra_spec : Prop :=
  ∀ b d : ℝ, b ≠ 0 → d ≠ 0 →
    (1 / (b * d)) ^ 2 + (1 / (2 * d ^ 2) - 1 / (2 * b ^ 2)) ^ 2 =
      (1 / (2 * d ^ 2) + 1 / (2 * b ^ 2)) ^ 2

theorem target_lemma : lemma_ford_circle_algebra_spec := by
  intro b d hb hd
  field_simp <;> ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

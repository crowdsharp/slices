/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_routh_hurwitz_3_factor_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_routh_hurwitz_3_factor_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-routh-hurwitz-3-factor`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-routh-hurwitz-3-factor/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Routh–Hurwitz Cubic Positivity: a_1 a_2 - a_0 = -(r_1+r_2)(r_2+r_3)(r_3+r_1) > 0 -/
noncomputable def lemma_routh_hurwitz_3_factor_spec : Prop :=
  ∀ r1 r2 r3 : ℝ,
    (-(r1 + r2 + r3)) * (r1 * r2 + r2 * r3 + r3 * r1) - (-(r1 * r2 * r3)) =
      -(r1 + r2) * (r2 + r3) * (r3 + r1)

theorem target_lemma : lemma_routh_hurwitz_3_factor_spec := by
  intro r₁ r₂ r₃
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

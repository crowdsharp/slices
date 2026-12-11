/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w7_brahmagupta_2d_cauchy_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w7_brahmagupta_2d_cauchy_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w7-brahmagupta-2d-cauchy`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w7-brahmagupta-2d-cauchy/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — 2D Cauchy–Schwarz Immediate Corollary (ac + bd)² ≤ (a² + b²)(c² + d²) (`lemma-w7-brahmagupta-2d-cauchy`):
    Certifies 2D Cauchy–Schwarz by dropping (ad − bc)² ≥ 0. -/
def lemma_w7_brahmagupta_2d_cauchy_spec : Prop :=
  ∀ (a b c d : ℝ), (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2)

theorem target_lemma : lemma_w7_brahmagupta_2d_cauchy_spec  := by
  intro a b c d
  nlinarith [sq_nonneg (a*d-b*c)]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

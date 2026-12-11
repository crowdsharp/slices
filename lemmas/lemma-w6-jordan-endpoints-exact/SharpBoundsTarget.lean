/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_jordan_endpoints_exact_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_jordan_endpoints_exact_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-jordan-endpoints-exact`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-jordan-endpoints-exact/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Jordan Chord Exact Agreement at x = 0 and x = π/2 (`lemma-w6-jordan-endpoints-exact`):
    Verifies exact equality of the Jordan lower chord (2/π)x with sin x at both endpoints 0 and π/2. -/
def lemma_w6_jordan_endpoints_exact_spec : Prop :=
  (2 / Real.pi) * 0 = Real.sin 0 ∧ (2 / Real.pi) * (Real.pi / 2) = Real.sin (Real.pi / 2)



theorem target_lemma : lemma_w6_jordan_endpoints_exact_spec  := by
  constructor
  · simp
  · rw [Real.sin_pi_div_two]
    field_simp [Real.pi_pos.ne']

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w7_stewart_apollonius_median_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w7_stewart_apollonius_median_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w7-stewart-apollonius-median`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w7-stewart-apollonius-median/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Apollonius Median Theorem Special Case (m = n = a/2 ⇒ b² + c² = 2 d² + a²/2) (`lemma-w7-stewart-apollonius-median`):
    Certifies Apollonius's theorem as the midpoint specialization of Stewart's identity. -/
def lemma_w7_stewart_apollonius_median_spec : Prop :=
  ∀ (n d b c : ℝ), n ≠ 0 → b ^ 2 * n + c ^ 2 * n = (n + n) * (d ^ 2 + n * n) →
    b ^ 2 + c ^ 2 = 2 * (d ^ 2 + n ^ 2)



theorem target_lemma : lemma_w7_stewart_apollonius_median_spec  := by
  intro n d b c hn h
  apply mul_left_cancel₀ hn
  linear_combination h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

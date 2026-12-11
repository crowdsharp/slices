/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_schur_expanded_identity_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_schur_expanded_identity_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-schur-expanded-identity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-schur-expanded-identity/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Expanded Schur Identity: ∑ a(a−b)(a−c) = a³ + b³ + c³ + 3abc − (a²b + a²c + b²a + b²c + c²a + c²b) (`lemma-w6-schur-expanded-identity`):
    Verifies the exact polynomial expansion linking Schur's inequality to the 3abc lower bound. -/
def lemma_w6_schur_expanded_identity_spec : Prop :=
  ∀ (a b c : ℝ),
    a * (a - b) * (a - c) + b * (b - c) * (b - a) + c * (c - a) * (c - b) =
      a ^ 3 + b ^ 3 + c ^ 3 + 3 * a * b * c -
        (a ^ 2 * b + a ^ 2 * c + b ^ 2 * a + b ^ 2 * c + c ^ 2 * a + c ^ 2 * b)



theorem target_lemma : lemma_w6_schur_expanded_identity_spec  := by
  intro a b c
  ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

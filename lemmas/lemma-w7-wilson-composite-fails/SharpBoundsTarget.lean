/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w7_wilson_composite_fails_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w7_wilson_composite_fails_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w7-wilson-composite-fails`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w7-wilson-composite-fails/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Wilson's Congruence Fails for Every Composite n > 4 ((n − 1)! ≡ 0 mod n) (`lemma-w7-wilson-composite-fails`):
    Verifies the composite counterexample witness at n = 6 where 5! ≡ 0 (mod 6). -/
def lemma_w7_wilson_composite_fails_spec : Prop :=
  Nat.factorial 5 % 6 = 0



theorem target_lemma : lemma_w7_wilson_composite_fails_spec  := by
  change Nat.factorial 5 % 6 = 0
  decide +kernel

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

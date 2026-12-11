/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w7_wilson_self_inverses_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w7_wilson_self_inverses_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w7-wilson-self-inverses`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w7-wilson-self-inverses/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — In ZMod p (p Prime), x² = 1 If and Only If x = 1 or x = −1 (`lemma-w7-wilson-self-inverses`):
    Certifies that 1 and −1 are the only self-inverse residues mod p. -/
def lemma_w7_wilson_self_inverses_spec : Prop :=
  ∀ (p : ℕ) [Fact (Nat.Prime p)] (x : ZMod p), x ^ 2 = 1 ↔ x = 1 ∨ x = -1



theorem target_lemma : lemma_w7_wilson_self_inverses_spec  := by
  intro p _ x
  have he : (x-1)*(x+1) = x^2-1 := by ring
  rw [← sub_eq_zero, ← he, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

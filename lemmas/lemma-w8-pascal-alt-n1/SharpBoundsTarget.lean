/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w8_pascal_alt_n1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w8_pascal_alt_n1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w8-pascal-alt-n1`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w8-pascal-alt-n1/ (exclude .lake/) -/

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Int.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Alternating Binomial Sum Base Case at n = 1 (1 − 1 = 0) (`lemma-w8-pascal-alt-n1`):
    Certifies the n = 1 base case of the alternating binomial sum. -/
def lemma_w8_pascal_alt_n1_spec : Prop :=
  (Nat.choose 1 0 : ℤ) - (Nat.choose 1 1 : ℤ) = 0

theorem target_lemma : lemma_w8_pascal_alt_n1_spec := by
  unfold lemma_w8_pascal_alt_n1_spec
  rw [Nat.choose_zero_right, Nat.choose_self, Int.sub_self]

#print axioms target_lemma

end CrowdSharp.Lemmas

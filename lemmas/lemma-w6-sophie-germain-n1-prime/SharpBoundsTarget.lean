/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_sophie_germain_n1_prime_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_sophie_germain_n1_prime_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-sophie-germain-n1-prime`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-sophie-germain-n1-prime/ (exclude .lake/) -/

import Mathlib.Data.Nat.Prime.Defs

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Unique Prime Value: n = 1 Gives 1⁴ + 4 = 5 (Prime) (`lemma-w6-sophie-germain-n1-prime`):
    Verifies that n = 1 is the unique positive integer making n⁴ + 4 prime. -/
def lemma_w6_sophie_germain_n1_prime_spec : Prop :=
  Nat.Prime (1 ^ 4 + 4)

theorem target_lemma : lemma_w6_sophie_germain_n1_prime_spec := by
  unfold lemma_w6_sophie_germain_n1_prime_spec
  decide +kernel

#print axioms target_lemma

end CrowdSharp.Lemmas

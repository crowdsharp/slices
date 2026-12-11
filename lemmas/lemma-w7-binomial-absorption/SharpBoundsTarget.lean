/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w7_binomial_absorption_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w7_binomial_absorption_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w7-binomial-absorption`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w7-binomial-absorption/ (exclude .lake/) -/

import Mathlib.Data.Nat.Choose.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Binomial Absorption Identity (k + 1) C(n + 1, k + 1) = (n + 1) C(n, k) (`lemma-w7-binomial-absorption`):
    Certifies the committee-chair double-counting identity powering weighted binomial sums. -/
def lemma_w7_binomial_absorption_spec : Prop :=
  ∀ (n k : ℕ), (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k

theorem target_lemma : lemma_w7_binomial_absorption_spec := by
  intro n k
  rw [Nat.mul_comm (k + 1)]
  exact (Nat.add_one_mul_choose_eq n k).symm

#print axioms target_lemma

end CrowdSharp.Lemmas

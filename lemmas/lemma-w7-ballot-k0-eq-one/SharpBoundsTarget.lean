/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w7_ballot_k0_eq_one/ -/

import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Lemmas

/-- Ballot Boundary Identity B(n, 0) = 1. -/
noncomputable def lemma_w7_ballot_k0_eq_one_spec : Prop :=
  ∀ n : ℕ, ((n - 0 + 1) * Nat.choose (n + 0) 0) / (n + 1) = 1

theorem target_lemma : lemma_w7_ballot_k0_eq_one_spec := by
  intro n
  simp [Nat.div_self (Nat.succ_pos n)]

#print axioms target_lemma

end CrowdSharp.Lemmas

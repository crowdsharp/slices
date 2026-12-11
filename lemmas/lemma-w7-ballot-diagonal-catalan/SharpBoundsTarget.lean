/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w7_ballot_diagonal_catalan/ -/

import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Lemmas

/-- Ballot Diagonal Reduces to Catalan B(n, n) = C_n. -/
noncomputable def lemma_w7_ballot_diagonal_catalan_spec : Prop :=
  ∀ n : ℕ, ((n - n + 1) * Nat.choose (n + n) n) / (n + 1) = Nat.choose (2 * n) n / (n + 1)

theorem target_lemma : lemma_w7_ballot_diagonal_catalan_spec := by
  intro n
  have h : 2 * n = n + n := by omega
  simp [h]

#print axioms target_lemma

end CrowdSharp.Lemmas

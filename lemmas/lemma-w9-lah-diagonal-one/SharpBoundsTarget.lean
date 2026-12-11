/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w9_lah_diagonal_one/ -/

import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Lemmas

/-- Lah Diagonal Identity L(n, n) = 1. -/
noncomputable def lemma_w9_lah_diagonal_one_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → Nat.choose (n - 1) (n - 1) * (Nat.factorial n / Nat.factorial n) = 1

theorem target_lemma : lemma_w9_lah_diagonal_one_spec := by
  intro n _
  simp [Nat.div_self (Nat.factorial_pos n)]

#print axioms target_lemma

end CrowdSharp.Lemmas

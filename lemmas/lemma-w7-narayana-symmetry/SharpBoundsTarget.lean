/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w7_narayana_symmetry/ -/

import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Lemmas

/-- Narayana Peak Symmetry N(n, k) = N(n, n + 1 - k). -/
noncomputable def lemma_w7_narayana_symmetry_spec : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k ≤ n → Nat.choose n k * Nat.choose n (k - 1) = Nat.choose n (n + 1 - k) * Nat.choose n (n - k)

theorem target_lemma : lemma_w7_narayana_symmetry_spec := by
  intro n k hk hkn
  have h₁ : n + 1 - k = n - (k - 1) := by omega
  have h₂ : k - 1 ≤ n := by omega
  rw [h₁, Nat.choose_symm h₂, Nat.choose_symm hkn, Nat.mul_comm]

#print axioms target_lemma

end CrowdSharp.Lemmas

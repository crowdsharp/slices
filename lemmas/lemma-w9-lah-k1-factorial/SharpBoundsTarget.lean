/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w9_lah_k1_factorial/ -/

import Mathlib.Data.Nat.Choose.Basic

namespace CrowdSharp.Lemmas

/-- Lah Single-List Identity L(n, 1) = n!. -/
noncomputable def lemma_w9_lah_k1_factorial_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → Nat.choose (n - 1) 0 * (Nat.factorial n / Nat.factorial 1) = Nat.factorial n

theorem target_lemma : lemma_w9_lah_k1_factorial_spec := by
  intro n _
  simp

#print axioms target_lemma

end CrowdSharp.Lemmas

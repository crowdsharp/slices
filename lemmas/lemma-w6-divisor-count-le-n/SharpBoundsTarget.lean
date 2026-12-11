/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w6_divisor_count_le_n/ -/

import Mathlib.NumberTheory.Divisors

namespace CrowdSharp.Lemmas

/-- Trivial Divisor Count Upper Bound d(n) ≤ n. -/
noncomputable def lemma_w6_divisor_count_le_n_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → (Nat.divisors n).card ≤ n

theorem target_lemma : lemma_w6_divisor_count_le_n_spec := by
  intro n _
  exact Nat.card_divisors_le_self n

#print axioms target_lemma

end CrowdSharp.Lemmas

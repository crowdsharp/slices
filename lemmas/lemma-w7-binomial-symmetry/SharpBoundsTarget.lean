/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w7_binomial_symmetry_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w7_binomial_symmetry_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w7-binomial-symmetry`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w7-binomial-symmetry/ (exclude .lake/) -/

import Mathlib.Data.Nat.Choose.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Pascal Row Symmetry C(n, n − k) = C(n, k) for k ≤ n (`lemma-w7-binomial-symmetry`):
    Certifies binomial symmetry converting Vandermonde into a sum of squares. -/
def lemma_w7_binomial_symmetry_spec : Prop :=
  ∀ (n k : ℕ), k ≤ n → Nat.choose n (n - k) = Nat.choose n k

theorem target_lemma : lemma_w7_binomial_symmetry_spec := by
  intro n k hk
  exact Nat.choose_symm hk

#print axioms target_lemma

end CrowdSharp.Lemmas

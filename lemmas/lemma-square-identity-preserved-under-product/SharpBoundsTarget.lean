/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_square_identity_preserved_under_product_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_square_identity_preserved_under_product_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-square-identity-preserved-under-product`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-square-identity-preserved-under-product/ (exclude .lake/) -/

import Mathlib.Data.Nat.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Multiplicative Factorization Preservation of Squared Sums (A₃ = A₁² ∧ B₃ = B₁² ⟹ A₃ · B₃ = (A₁ · B₁)²) (`lemma-square-identity-preserved-under-product`): Proves that any pair of multiplicative divisor sums satisfying F(p^e) = G(p^e)² on prime powers satisfies F(n) = G(n)² for all positive integers n. -/
def lemma_square_identity_preserved_under_product_spec : Prop :=
  ∀ (a3 a1 b3 b1 : ℕ), a3 = a1 ^ 2 → b3 = b1 ^ 2 → a3 * b3 = (a1 * b1) ^ 2


theorem target_lemma : lemma_square_identity_preserved_under_product_spec := by
  intro a3 a1 b3 b1 ha hb
  rw [ha,hb,Nat.mul_pow]

#print axioms target_lemma

end CrowdSharp.Lemmas

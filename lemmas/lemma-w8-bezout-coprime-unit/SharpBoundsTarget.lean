/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w8_bezout_coprime_unit_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w8_bezout_coprime_unit_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w8-bezout-coprime-unit`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w8-bezout-coprime-unit/ (exclude .lake/) -/

import Mathlib.Data.Int.GCD

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Coprime Bézout Specialization (gcd(a, b) = 1 ⇒ ∃ x y, a x + b y = 1) (`lemma-w8-bezout-coprime-unit`):
    Certifies the coprime unit combination underpinning Euclid's lemma and modular inverses. -/
def lemma_w8_bezout_coprime_unit_spec : Prop :=
  ∀ (a b : ℕ), Nat.gcd a b = 1 → ∃ x y : ℤ, (a : ℤ) * x + (b : ℤ) * y = 1

theorem target_lemma : lemma_w8_bezout_coprime_unit_spec := by
  intro a b h
  refine ⟨Nat.gcdA a b, Nat.gcdB a b, ?_⟩
  rw [← Nat.gcd_eq_gcd_ab, h, Int.natCast_one]

#print axioms target_lemma

end CrowdSharp.Lemmas

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w8_bezout_gcd_divides_comb_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w8_bezout_gcd_divides_comb_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w8-bezout-gcd-divides-comb`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w8-bezout-gcd-divides-comb/ (exclude .lake/) -/

import Mathlib.Data.Int.GCD

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — gcd(a, b) Divides Every Integer Linear Combination a x + b y (`lemma-w8-bezout-gcd-divides-comb`):
    Certifies that gcd(a, b) is the minimal positive integer representable as a x + b y. -/
def lemma_w8_bezout_gcd_divides_comb_spec : Prop :=
  ∀ (a b : ℕ) (x y : ℤ), (Nat.gcd a b : ℤ) ∣ ((a : ℤ) * x + (b : ℤ) * y)

theorem target_lemma : lemma_w8_bezout_gcd_divides_comb_spec := by
  intro a b x y
  exact Int.dvd_add
    (Int.dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a b)) (Int.dvd_mul_right _ x))
    (Int.dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a b)) (Int.dvd_mul_right _ y))

#print axioms target_lemma

end CrowdSharp.Lemmas

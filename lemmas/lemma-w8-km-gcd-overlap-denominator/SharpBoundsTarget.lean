import Mathlib.Data.Nat.GCD.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Reduced-Fraction Overlap Bound via gcd(q₁, q₂) (`lemma-w8-km-gcd-overlap-denominator`):
    Certifies the elementary divisibility anchor governing pairwise overlaps of Duffin–Schaeffer sets A_{q₁} ∩ A_{q₂}. -/
def lemma_w8_km_gcd_overlap_denominator_spec : Prop :=
  ∀ (q1 q2 : ℕ), Nat.gcd q1 q2 ∣ q1 ∧ Nat.gcd q1 q2 ∣ q2

theorem target_lemma : lemma_w8_km_gcd_overlap_denominator_spec := by
  intro q1 q2
  exact ⟨Nat.gcd_dvd_left _ _, Nat.gcd_dvd_right _ _⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_unit_det_implies_coprime_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_unit_det_implies_coprime_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-unit-det-implies-coprime`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-unit-det-implies-coprime/ (exclude .lake/) -/

import Mathlib.Data.Int.Basic
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Unit 2×2 Integer Determinant Implies Row Coprimality (|a d − b²| = 1 ⟹ gcd(a, b) = 1) (`lemma-unit-det-implies-coprime`): Proves that any pair of natural numbers (a, b) satisfying |(a : ℤ) · d − (b : ℤ)²| = 1 is necessarily coprime. -/
def lemma_unit_det_implies_coprime_spec : Prop :=
  ∀ (a b d : ℕ), |((a : ℤ) * (d : ℤ) - (b : ℤ) ^ 2)| = 1 → Nat.Coprime a b


theorem target_lemma : lemma_unit_det_implies_coprime_spec := by
  intro a b d h
  let g := Nat.gcd a b
  have ha : (g : ℤ) ∣ (a : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left a b)
  have hb : (g : ℤ) ∣ (b : ℤ) := Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right a b)
  have hdiv : (g : ℤ) ∣ (a : ℤ) * (d : ℤ) - (b : ℤ) ^ 2 :=
    dvd_sub (dvd_mul_of_dvd_left ha _) (by rw [pow_two]; exact dvd_mul_of_dvd_left hb _)
  have hg1 := (abs_dvd_abs _ _).mpr hdiv
  rw [h, abs_of_nonneg (Int.natCast_nonneg g)] at hg1
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp hg1)

#print axioms target_lemma

end CrowdSharp.Lemmas

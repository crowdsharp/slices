import BrunTitchmarsh.SmallPrimeEnvelope

/-! The small-first-prime branch with an arbitrary real lower origin.
This is the restricted max-envelope of the revised manuscript's Lemma 3.1(2). -/
namespace BrunTitchmarsh
open Finset
open scoped Classical

noncomputable def shiftedSmallPrimeEnvelope (r : ℕ) (x₀ : ℝ) (k : ℕ) : ℕ :=
  ((primesLE r).filter (fun p : ℕ => x₀ < (p : ℝ))).sup
    (fun p => Nat.primeCounting (p + k - 1) - Nat.primeCounting (p - 1))

noncomputable def shiftedPrimeEnvelope (Q r : ℕ) (x₀ : ℝ) (k : ℕ) : ℕ :=
  max (upperEnvelope Q k) (shiftedSmallPrimeEnvelope r x₀ k)

theorem primeInterval_card_le_shiftedEnvelope {Q r : ℕ} {x₀ x y : ℝ} (hQ : 0 < Q)
    (hfactors : ∀ q : ℕ, q.Prime → q ∣ Q → q ≤ r) (hx₀ : x₀ ≤ x) :
    (primeInterval x y).card ≤ shiftedPrimeEnvelope Q r x₀ ⌈y⌉₊ := by
  classical
  by_cases hs : (primeInterval x y).Nonempty
  · let p₁ := (primeInterval x y).min' hs
    have hp₁ := mem_primeInterval.mp ((primeInterval x y).min'_mem hs)
    have hmembers : ∀ p ∈ primeInterval x y, p.Prime ∧ p₁ ≤ p ∧ (p : ℝ) ≤ x + y := by
      intro p hp
      have hm := mem_primeInterval.mp hp
      exact ⟨hm.1, (primeInterval x y).min'_le p hp, hm.2.2⟩
    by_cases hr : r < p₁
    · exact (pinned_primes_le_envelope hQ hfactors hr hp₁.2.1 hmembers).trans (le_max_left _ _)
    · have hsmall := pinned_primes_le_primeCounting hp₁.2.1 hmembers
      have hsup : Nat.primeCounting (p₁ + ⌈y⌉₊ - 1) - Nat.primeCounting (p₁ - 1) ≤
          shiftedSmallPrimeEnvelope r x₀ ⌈y⌉₊ :=
        le_sup (s := (primesLE r).filter (fun p : ℕ => x₀ < (p : ℝ)))
          (f := fun p => Nat.primeCounting (p + ⌈y⌉₊ - 1) - Nat.primeCounting (p - 1))
          (mem_filter.mpr ⟨mem_primesLE.mpr ⟨by omega, hp₁.1⟩, hx₀.trans_lt hp₁.2.1⟩)
      exact (hsmall.trans hsup).trans (le_max_right _ _)
  · simp only [not_nonempty_iff_eq_empty.mp hs, card_empty, Nat.zero_le]

theorem primeCounting_le_shiftedEnvelope {Q r : ℕ} {x₀ x y : ℝ} (hQ : 0 < Q)
    (hfactors : ∀ q : ℕ, q.Prime → q ∣ Q → q ≤ r) (hx₀ : x₀ ≤ x) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ shiftedPrimeEnvelope Q r x₀ ⌈y⌉₊ := by
  unfold intervalPrimeCount
  rw [← primeInterval_card_eq_primeCounting_sub hx hy]
  exact_mod_cast primeInterval_card_le_shiftedEnvelope (x := x) (y := y) hQ hfactors hx₀


/-- For natural thresholds, the envelope has an executable exact form. -/
def natShiftedPrimeEnvelope (Q r b k : ℕ) : ℕ :=
  max (upperEnvelope Q k) (((primesLE r).filter (fun p => b < p)).sup
    (fun p => Nat.primeCounting (p + k - 1) - Nat.primeCounting (p - 1)))

theorem shiftedPrimeEnvelope_nat (Q r b k : ℕ) :
    shiftedPrimeEnvelope Q r (b : ℝ) k = natShiftedPrimeEnvelope Q r b k := by
  simp only [shiftedPrimeEnvelope, shiftedSmallPrimeEnvelope, natShiftedPrimeEnvelope,
    Nat.cast_lt]

theorem primeCounting_le_natShiftedEnvelope30 {b : ℕ} {x y : ℝ}
    (hx : (b : ℝ) ≤ x) (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ natShiftedPrimeEnvelope 30 5 b ⌈y⌉₊ := by
  rw [← shiftedPrimeEnvelope_nat]
  exact primeCounting_le_shiftedEnvelope (by norm_num) prime_factors_30_le hx
    ((Nat.cast_nonneg b).trans hx) hy

end BrunTitchmarsh

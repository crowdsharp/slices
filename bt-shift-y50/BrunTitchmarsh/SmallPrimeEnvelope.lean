import BrunTitchmarsh.PrimeCounting
import BrunTitchmarsh.OriginTransfer

/-! The small-first-prime branch of the finite cluster reduction. -/
namespace BrunTitchmarsh
open Finset

def smallPrimeEnvelope (r k : ℕ) : ℕ :=
  (primesLE r).sup (fun p => Nat.primeCounting (p + k - 1) - Nat.primeCounting (p - 1))

def globalPrimeEnvelope (Q r k : ℕ) : ℕ := max (upperEnvelope Q k) (smallPrimeEnvelope r k)

theorem pinned_primes_le_primeCounting {s : Finset ℕ} {p₁ : ℕ} {x y : ℝ}
    (hfirst : x < (p₁ : ℝ))
    (hs : ∀ p ∈ s, p.Prime ∧ p₁ ≤ p ∧ (p : ℝ) ≤ x + y) :
    s.card ≤ Nat.primeCounting (p₁ + ⌈y⌉₊ - 1) - Nat.primeCounting (p₁ - 1) := by
  have hsub : s ⊆ primesLE (p₁ + ⌈y⌉₊ - 1) \ primesLE (p₁ - 1) := by
    intro p hp
    obtain ⟨hprime, hl, hu⟩ := hs p hp
    have hpin := pin_offset_lt_ceil hfirst hl hu
    have hpos := hprime.two_le
    rw [mem_sdiff, mem_primesLE, mem_primesLE]
    refine ⟨⟨by omega, hprime⟩, ?_⟩
    rintro ⟨hbad, _⟩
    have hp₁pos : 0 < p₁ := by
      by_contra h
      have hz : p₁ = 0 := by omega
      simp only [hz, Nat.zero_sub] at hbad
      omega
    omega
  have hsub' : primesLE (p₁ - 1) ⊆ primesLE (p₁ + ⌈y⌉₊ - 1) := by
    intro p hp
    rw [mem_primesLE] at hp ⊢
    exact ⟨by omega, hp.2⟩
  have h := card_le_card hsub
  rw [card_sdiff_of_subset hsub', primesLE_card, primesLE_card] at h
  exact h

theorem primeInterval_card_le_globalEnvelope {Q r : ℕ} {x y : ℝ} (hQ : 0 < Q)
    (hfactors : ∀ q : ℕ, q.Prime → q ∣ Q → q ≤ r) :
    (primeInterval x y).card ≤ globalPrimeEnvelope Q r ⌈y⌉₊ := by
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
          smallPrimeEnvelope r ⌈y⌉₊ :=
        le_sup (s := primesLE r)
          (f := fun p => Nat.primeCounting (p + ⌈y⌉₊ - 1) - Nat.primeCounting (p - 1))
          (mem_primesLE.mpr ⟨by omega, hp₁.1⟩)
      exact (hsmall.trans hsup).trans (le_max_right _ _)
  · simp only [not_nonempty_iff_eq_empty.mp hs, card_empty, Nat.zero_le]

theorem primeCounting_le_globalEnvelope {Q r : ℕ} {x y : ℝ} (hQ : 0 < Q)
    (hfactors : ∀ q : ℕ, q.Prime → q ∣ Q → q ≤ r) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ globalPrimeEnvelope Q r ⌈y⌉₊ := by
  unfold intervalPrimeCount
  rw [← primeInterval_card_eq_primeCounting_sub hx hy]
  exact_mod_cast primeInterval_card_le_globalEnvelope (x := x) (y := y) hQ hfactors

theorem prime_factors_30_le (q : ℕ) (hq : q.Prime) (hd : q ∣ 30) : q ≤ 5 := by
  rw [show 30 = 2 * 3 * 5 by norm_num] at hd
  simp only [hq.dvd_mul] at hd
  rcases hd with ((h | h) | h)
  all_goals have hle := Nat.le_of_dvd (by norm_num) h
  all_goals omega

theorem primeCounting_le_globalEnvelope30 {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ globalPrimeEnvelope 30 5 ⌈y⌉₊ :=
  primeCounting_le_globalEnvelope (by norm_num) prime_factors_30_le hx hy

theorem primeCounting_le_upperEnvelope30 {x y : ℝ} (hx : 5 ≤ x) (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ upperEnvelope 30 ⌈y⌉₊ := by
  unfold intervalPrimeCount
  rw [← primeInterval_card_eq_primeCounting_sub (by linarith) hy]
  exact_mod_cast primeInterval_card_le_envelope (by norm_num : 0 < 30) prime_factors_30_le hx

end BrunTitchmarsh

import BrunTitchmarsh.PrimePinning
import Mathlib.NumberTheory.PrimeCounting

/-! Identify the interval finset with the manuscript's difference of prime counts. -/
namespace BrunTitchmarsh
open Finset

def primesLE (n : ℕ) : Finset ℕ := (range (n + 1)).filter Nat.Prime

theorem mem_primesLE {n p : ℕ} : p ∈ primesLE n ↔ p ≤ n ∧ p.Prime := by
  simp [primesLE, Nat.lt_succ_iff]

theorem primesLE_card (n : ℕ) : (primesLE n).card = Nat.primeCounting n := by
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  rfl

theorem primeInterval_eq_sdiff {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    primeInterval x y = primesLE ⌊x + y⌋₊ \ primesLE ⌊x⌋₊ := by
  ext p
  rw [mem_primeInterval, mem_sdiff, mem_primesLE, mem_primesLE]
  have hxy : 0 ≤ x + y := by linarith
  constructor
  · rintro ⟨hp, hl, hu⟩
    refine ⟨⟨Nat.le_floor hu, hp⟩, ?_⟩
    rintro ⟨hle, _⟩
    have hlt := (Nat.floor_lt hx).mpr hl
    omega
  · rintro ⟨⟨hu, hp⟩, hn⟩
    have hl : ⌊x⌋₊ < p := by
      by_contra hc
      exact hn ⟨by omega, hp⟩
    exact ⟨hp, (Nat.floor_lt hx).mp hl, (Nat.le_floor_iff hxy).mp hu⟩

theorem primeInterval_card_eq_primeCounting_sub {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (primeInterval x y).card = Nat.primeCounting ⌊x + y⌋₊ - Nat.primeCounting ⌊x⌋₊ := by
  have hs : primesLE ⌊x⌋₊ ⊆ primesLE ⌊x + y⌋₊ := by
    intro p hp
    obtain ⟨hle, hprime⟩ := mem_primesLE.mp hp
    apply mem_primesLE.mpr
    exact ⟨hle.trans (Nat.floor_mono (by linarith)), hprime⟩
  rw [primeInterval_eq_sdiff hx hy, card_sdiff_of_subset hs, primesLE_card, primesLE_card]

/-- The exact π(x+y)-π(x) form of Lemma 3.1(2), for the principal finite-audit wheel. -/
theorem primeCounting_sub_le_30030 {x y : ℝ} (hx : 13 ≤ x) (hy : 0 ≤ y) :
    Nat.primeCounting ⌊x + y⌋₊ - Nat.primeCounting ⌊x⌋₊ ≤ upperEnvelope 30030 ⌈y⌉₊ := by
  rw [← primeInterval_card_eq_primeCounting_sub (by linarith : 0 ≤ x) hy]
  exact primeInterval_card_le_30030 hx

end BrunTitchmarsh

import RamanujanPrimesDag.Specs
import Mathlib.Data.Nat.PrimeFin

namespace RamanujanPrimesDag.ApiAdapter
open RamanujanPrimesDag.Specs

private theorem piNat_eq_count (m : ℕ) : piNat m = Nat.count Nat.Prime (m + 1) := by
  rw [piNat, Nat.count_eq_card_filter_range]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, h⟩, hp⟩
    exact ⟨by omega, hp⟩
  · rintro ⟨h, hp⟩
    exact ⟨⟨hp.one_lt.le, by omega⟩, hp⟩

theorem api_adapter_ok : ApiAdapterSpec := by
  constructor
  · intro m
    let all := (Finset.Icc 1 m).filter Nat.Prime
    have h₁ : all.filter (fun p => m / 2 < p) =
        (Finset.Icc (m / 2 + 1) m).filter Nat.Prime := by
      ext p
      simp only [all, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨_, hm⟩, hp⟩, hmid⟩
        exact ⟨⟨by omega, hm⟩, hp⟩
      · rintro ⟨⟨hmid, hm⟩, hp⟩
        exact ⟨⟨⟨by omega, hm⟩, hp⟩, by omega⟩
    have h₂ : all.filter (fun p => ¬ m / 2 < p) = (Finset.Icc 1 (m / 2)).filter Nat.Prime := by
      ext p
      simp only [all, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨hp₁, _⟩, hp⟩, hmid⟩
        exact ⟨⟨hp₁, by omega⟩, hp⟩
      · rintro ⟨⟨hp₁, hmid⟩, hp⟩
        exact ⟨⟨⟨hp₁, hmid.trans (Nat.div_le_self _ _)⟩, hp⟩, by omega⟩
    simpa only [h₁, h₂, all, shortPrimeCount, piNat] using
      (Finset.card_filter_add_card_filter_not (s := all) (p := fun p => m / 2 < p))
  · intro n m hn
    have h : Nat.count Nat.Prime (m + 1) ≤ n - 1 ↔ m + 1 ≤ Nat.nth Nat.Prime (n - 1) :=
      Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime
    rw [piNat_eq_count]
    constructor
    · omega
    · omega

#print axioms api_adapter_ok
end RamanujanPrimesDag.ApiAdapter

import NthPrimeDag.Specs
import Mathlib.Data.Nat.PrimeFin

namespace NthPrimeDag.ApiAdapter
open NthPrimeDag.Specs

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
  intro n m hn
  have h : Nat.count Nat.Prime (m + 1) ≤ n - 1 ↔ m + 1 ≤ Nat.nth Nat.Prime (n - 1) :=
    Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime
  rw [piNat_eq_count, nthPrime1]
  constructor <;> omega

#print axioms api_adapter_ok
end NthPrimeDag.ApiAdapter

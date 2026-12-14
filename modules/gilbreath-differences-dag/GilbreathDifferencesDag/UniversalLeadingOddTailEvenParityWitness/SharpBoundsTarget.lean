import GilbreathDifferencesDag.Specs
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin

open scoped Classical

namespace GilbreathDifferencesDag.UniversalLeadingOddTailEvenParityWitness


theorem universal_parity_gilbreath_ok : GilbreathDifferencesDag.Specs.UniversalLeadingOddTailEvenParityWitnessSpec := by

  intro m hm
  have hOddPrime (k : ℕ) (hk : 1 ≤ k) : Specs.gilbreathRow 0 k % 2 = 1 := by
    change Nat.nth Nat.Prime k % 2 = 1
    have hp := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k
    have hg := Nat.nth_strictMono Nat.infinite_setOfPred_prime (show 0 < k by omega)
    rw [Nat.nth_prime_zero_eq_two] at hg
    exact Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  induction m with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m
    · constructor
      · rw [Specs.gilbreathRow]
        have h₁ := hOddPrime 1 (by omega)
        have h₀ : Specs.gilbreathRow 0 0 = 2 := Nat.nth_prime_zero_eq_two
        change (Int.natAbs ((Specs.gilbreathRow 0 1 : ℤ) - (Specs.gilbreathRow 0 0 : ℤ))) % 2 = 1
        omega
      · intro k hk
        rw [Specs.gilbreathRow]
        have h₁ := hOddPrime (k+1) (by omega)
        have h₀ := hOddPrime k hk
        omega
    · obtain ⟨h₀,h₁⟩ := ih (by omega)
      constructor
      · rw [Specs.gilbreathRow]
        have ht := h₁ 1 (by omega)
        change (Int.natAbs ((Specs.gilbreathRow (m+1) 1 : ℤ) -
          (Specs.gilbreathRow (m+1) 0 : ℤ))) % 2 = 1
        omega
      · intro k hk
        rw [Specs.gilbreathRow]
        have ha := h₁ k hk
        have hb := h₁ (k+1) (by omega)
        omega


end GilbreathDifferencesDag.UniversalLeadingOddTailEvenParityWitness

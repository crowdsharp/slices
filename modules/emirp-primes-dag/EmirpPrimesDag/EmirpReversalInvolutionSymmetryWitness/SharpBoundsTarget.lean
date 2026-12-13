import EmirpPrimesDag.Specs
import Mathlib.Data.Nat.Digits.Lemmas

open scoped Classical

namespace EmirpPrimesDag.EmirpReversalInvolutionSymmetryWitness

open EmirpPrimesDag.Specs

theorem emirp_rev_involution_ok : EmirpPrimesDag.Specs.EmirpReversalInvolutionSymmetryWitnessSpec := by
  intro p hp11 hp
  have hlast : p % 10 ≠ 0 := by
    intro h
    have hd : 2 ∣ p := (by decide : 2 ∣ 10).trans (Nat.dvd_of_mod_eq_zero h)
    rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  have hdr : Nat.digits 10 (rev10 p) = (Nat.digits 10 p).reverse := by
    unfold rev10
    apply Nat.digits_ofDigits 10 (by decide)
    · intro k hk
      exact Nat.digits_lt_base (by decide : 1 < 10) (List.mem_reverse.mp hk)
    · intro h
      have hn : Nat.digits 10 p ≠ [] := by
        intro he
        apply h
        simp [he]
      have he (l : List ℕ) (hl : l ≠ []) : l.head! = l.head hl := by
        cases l with
        | nil => exact (hl rfl).elim
        | cons => rfl
      rw [List.getLast_reverse, ← he _ hn, Nat.head!_digits (by decide : 10 ≠ 1)]
      exact hlast
  have hi : rev10 (rev10 p) = p := by
    unfold rev10 at ⊢
    rw [show Nat.digits 10 (Nat.ofDigits 10 (Nat.digits 10 p).reverse) =
      (Nat.digits 10 p).reverse from hdr, List.reverse_reverse, Nat.ofDigits_digits]
  exact ⟨hi, fun h _ he => h (he.symm.trans hi)⟩

end EmirpPrimesDag.EmirpReversalInvolutionSymmetryWitness

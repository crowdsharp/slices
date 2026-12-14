import AgohGiugaDag.Specs
import Mathlib.FieldTheory.Finite.Basic

open scoped Classical

namespace AgohGiugaDag.FermatPrimeDirectionWitness


theorem fermat_prime_giuga_ok : AgohGiugaDag.Specs.FermatPrimeDirectionWitnessSpec := by

  intro p hp
  let _prime : Fact p.Prime := ⟨hp⟩
  have hp1 : 1 ≤ p := hp.pos
  have hCast : (((∑ k ∈ Finset.Icc 1 (p-1), k^(p-1)) + 1 : ℕ) : ZMod p) = 0 := by
    have hsum : (∑ k ∈ Finset.Icc 1 (p-1), (k : ZMod p)^(p-1)) = ((p-1 : ℕ) : ZMod p) := by
      calc
        _ = ∑ _k ∈ Finset.Icc 1 (p-1), (1 : ZMod p) := by
          apply Finset.sum_congr rfl
          intro k hk
          obtain ⟨hk1,hkp⟩ := Finset.mem_Icc.mp hk
          apply ZMod.pow_card_sub_one_eq_one
          intro hz
          have hd := (ZMod.natCast_eq_zero_iff k p).mp hz
          exact (by omega : ¬ p≤k) (Nat.le_of_dvd (by omega) hd)
        _ = _ := by simp
    rw [Nat.cast_add, Nat.cast_sum]
    simp only [Nat.cast_pow, hsum, Nat.cast_one]
    have hh : (((p-1)+1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.sub_add_cancel hp1,ZMod.natCast_self]
    rwa [Nat.cast_add, Nat.cast_one] at hh
  exact Nat.dvd_iff_mod_eq_zero.mp ((ZMod.natCast_eq_zero_iff _ p).mp hCast)


end AgohGiugaDag.FermatPrimeDirectionWitness

import OreHarmonicDivisorDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.GCD.Basic

open scoped Classical

namespace OreHarmonicDivisorDag.PrimePowerNoOreHarmonicEliminator


theorem prime_pow_no_ore_ok : OreHarmonicDivisorDag.Specs.PrimePowerNoOreHarmonicEliminatorSpec := by
  intro p a hp ha hdiv
  let s := ∑ i ∈ Finset.range (a + 1), p ^ i
  have hc : Specs.divCount (p ^ a) = a + 1 := by
    simp [Specs.divCount, Nat.divisors_prime_pow hp]
  have hs : Specs.divSum (p ^ a) = s := by
    simpa [Specs.divSum, s] using (Nat.sum_divisors_prime_pow (k := a) (f := id) hp)
  rw [hc, hs] at hdiv
  have hgeom : s = 1 + p * ∑ i ∈ Finset.range a, p ^ i := by
    simp only [s, Finset.sum_range_succ', pow_zero, pow_succ', Finset.mul_sum]
    omega
  have hnd : ¬ p ∣ s := by
    intro h
    have hmod := Nat.mod_eq_zero_of_dvd h
    rw [hgeom, Nat.add_mod] at hmod
    simp [Nat.mod_eq_of_lt hp.one_lt] at hmod
  have hcop : Nat.Coprime s (p ^ a) := ((hp.coprime_iff_not_dvd.mpr hnd).pow_left a).symm
  have hda := hcop.dvd_of_dvd_mul_left hdiv
  have hgt : a + 1 < s := by
    calc
      a + 1 = ∑ _ ∈ Finset.range (a + 1), (1 : ℕ) := by simp
      _ < s :=
        Finset.sum_lt_sum
          (fun i _ => Nat.succ_le_of_lt (pow_pos hp.pos _))
          ⟨1, Finset.mem_range.mpr (by omega), by simpa using hp.one_lt⟩
  have hz := Nat.le_of_dvd (by omega : 0 < a + 1) hda
  omega

end OreHarmonicDivisorDag.PrimePowerNoOreHarmonicEliminator

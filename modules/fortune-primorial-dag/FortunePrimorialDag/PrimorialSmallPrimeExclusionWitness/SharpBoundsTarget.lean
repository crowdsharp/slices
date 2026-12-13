import FortunePrimorialDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace FortunePrimorialDag.PrimorialSmallPrimeExclusionWitness


theorem primorial_small_prime_excl_ok : FortunePrimorialDag.Specs.PrimorialSmallPrimeExclusionWitnessSpec := by
  intro p m _ hm hprime
  let S := (Finset.Icc 1 p).filter Nat.Prime
  have hP : 0 < Specs.primorialUpTo p := by
    apply CanonicallyOrderedAdd.prod_pos.mpr
    intro a ha
    exact (Finset.mem_filter.mp ha).2.pos
  have hnot (q : ℕ) (hq : Nat.Prime q) (hqp : q ≤ p) : ¬ q ∣ m := by
    intro hqm
    have hqP : q ∣ Specs.primorialUpTo p :=
      Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.pos, hqp⟩, hq⟩)
    have hle := Nat.le_of_dvd hP hqP
    have hq1 := hq.two_le
    have hh := hprime.eq_one_or_self_of_dvd q (dvd_add hqP hqm)
    omega
  refine ⟨?_, hnot⟩
  by_contra h
  have hp' : m.minFac ≤ p := (Nat.minFac_le (by omega)).trans (by omega)
  exact hnot m.minFac (Nat.minFac_prime (by omega)) hp' m.minFac_dvd

end FortunePrimorialDag.PrimorialSmallPrimeExclusionWitness

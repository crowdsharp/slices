import ErdosPrimorialOffsetDag.Specs
import Mathlib.NumberTheory.Bertrand

open scoped Classical

namespace ErdosPrimorialOffsetDag.BertrandPrimeInsidePrimorialWindowWitness


theorem bertrand_in_primorial_ok : ErdosPrimorialOffsetDag.Specs.BertrandPrimeInsidePrimorialWindowWitnessSpec := by
  intro p hp h3
  let P := (Finset.Icc 1 p).filter Nat.Prime
  have h₂ : 2 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by decide, by omega⟩, Nat.prime_two⟩
  have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos, le_rfl⟩, hp⟩
  have hsubset : ({2, p} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact h₂
    · exact hpP
  have hdvd : 2 * p ∣ ErdosPrimorialOffsetDag.Specs.primorialUpTo p := by
    change 2 * p ∣ P.prod id
    have h := Finset.prod_dvd_prod_of_subset {2, p} P id hsubset
    simpa [Finset.prod_insert, show 2 ≠ p by omega] using h
  have hpos : 0 < ErdosPrimorialOffsetDag.Specs.primorialUpTo p := by
    change 0 < P.prod id
    exact Finset.prod_pos fun x hx => (Finset.mem_filter.mp hx).2.pos
  have hle := Nat.le_of_dvd hpos hdvd
  obtain ⟨q, hq, hpq, hqle⟩ := Nat.exists_prime_lt_and_le_two_mul p (by omega)
  have hqne : q ≠ 2 * p := by
    intro heq
    have hd : 2 ∣ q := ⟨p, heq⟩
    have he := hq.eq_one_or_self_of_dvd 2 hd
    omega
  exact ⟨hle, q, hq, hpq, (lt_of_le_of_ne hqle hqne).trans_le hle⟩

end ErdosPrimorialOffsetDag.BertrandPrimeInsidePrimorialWindowWitness

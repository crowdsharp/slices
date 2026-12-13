import CarmichaelNumbersDag.Specs
import Mathlib.Data.Nat.Squarefree

open scoped Classical

namespace CarmichaelNumbersDag.KorseltOddThreeFactorsEliminator

private theorem badPair (p q : ℕ) (hp : 2 ≤ p) (hpq : p < q) (h : (p*q-1)%(q-1) = 0) :
    False := by
  have hsucc : q-1+1=q := Nat.sub_add_cancel (by omega)
  have hh : p*(q-1)+p = p*q := by
    calc
      _ = p*((q-1)+1) := by rw [Nat.mul_add, Nat.mul_one]
      _ = _ := congrArg (fun z => p*z) hsucc
  have he : p*q-1 = p*(q-1)+(p-1) := by omega
  have hz : (p*(q-1))%(q-1)=0 := Nat.mod_eq_zero_of_dvd (dvd_mul_left (q-1) p)
  rw [he, Nat.add_mod, hz, Nat.zero_add, Nat.mod_mod,
    Nat.mod_eq_of_lt (show p-1 < q-1 by omega)] at h
  omega
theorem korselt_odd_three_factors_ok : CarmichaelNumbersDag.Specs.KorseltOddThreeFactorsEliminatorSpec := by
  intro n hN
  classical
  obtain ⟨hn,hcomp,hsq,hdiv⟩ := hN
  have hpFact := Nat.prod_primeFactors_of_squarefree hsq
  have hthree : 3 ≤ n.primeFactors.card := by
    by_contra! h
    have hh : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨ n.primeFactors.card = 2 := by omega
    rcases hh with h0|h1|h2
    · rw [Finset.card_eq_zero.mp h0, Finset.prod_empty] at hpFact
      omega
    · obtain ⟨p,e⟩ := Finset.card_eq_one.mp h1
      have hp := Nat.prime_of_mem_primeFactors (p := p) (n := n) (by simp [e])
      rw [e, Finset.prod_singleton] at hpFact
      exact hcomp (hpFact ▸ hp)
    · obtain ⟨p,q,hpq,e⟩ := Finset.card_eq_two.mp h2
      have hp : p ∈ n.primeFactors := by simp [e]
      have hq : q ∈ n.primeFactors := by simp [e]
      rw [e, Finset.prod_insert (by simpa using hpq), Finset.prod_singleton] at hpFact
      rcases lt_or_gt_of_ne hpq with hlt | hgt
      · apply badPair p q (Nat.prime_of_mem_primeFactors hp).two_le hlt
        simpa only [hpFact] using hdiv q hq
      · apply badPair q p (Nat.prime_of_mem_primeFactors hq).two_le hgt
        simpa only [Nat.mul_comm q p,hpFact] using hdiv p hp
  have hex : ∃ p ∈ n.primeFactors, p ≠ 2 := by
    by_contra! h
    have hh : n.primeFactors.card ≤ 1 := Finset.card_le_one.mpr
      (fun a ha b hb => (h a ha).trans (h b hb).symm)
    omega
  obtain ⟨p,hp,hp2⟩ := hex
  have ho : p % 2 = 1 := (Nat.prime_of_mem_primeFactors hp).mod_two_eq_one_iff_ne_two.mpr hp2
  have hd : 2 ∣ p-1 := by omega
  have he := hd.trans (Nat.dvd_of_mod_eq_zero (hdiv p hp))
  exact ⟨by omega,hthree⟩

end CarmichaelNumbersDag.KorseltOddThreeFactorsEliminator

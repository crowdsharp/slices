import CarmichaelNumbersDag.Specs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Ring

open scoped Classical

namespace CarmichaelNumbersDag.ChernickUniversalTripleAdapter


theorem chernick_universal_triple_ok : CarmichaelNumbersDag.Specs.ChernickUniversalTripleAdapterSpec := by
  intro m hm hp hq hr
  let p := 6*m+1
  let q := 12*m+1
  let r := 18*m+1
  change Specs.IsKorseltCarmichael (p*q*r)
  have pn : Nat.Prime p := hp
  have qn : Nat.Prime q := hq
  have rn : Nat.Prime r := hr
  have hpq : p.Coprime q := (Nat.coprime_primes pn qn).mpr (by dsimp [p,q]; omega)
  have hpr : p.Coprime r := (Nat.coprime_primes pn rn).mpr (by dsimp [p,r]; omega)
  have hqr : q.Coprime r := (Nat.coprime_primes qn rn).mpr (by dsimp [q,r]; omega)
  have hpq_r : (p*q).Coprime r := hpr.mul_left hqr
  have hpoly : p*q*r = 36*m*(36*m^2+11*m+1)+1 := by dsimp [p,q,r]; ring
  have hmin : 4 ≤ p*q*r := by
    rw [hpoly]
    have hh := Nat.mul_le_mul (show 4 ≤ 36*m by omega) (show 1 ≤ 36*m^2+11*m+1 by omega)
    omega
  refine ⟨hmin, ?_, ?_, ?_⟩
  · have hd : p ∣ p*q*r := (dvd_mul_right p q).trans (dvd_mul_right (p*q) r)
    have hh : p < p*q*r := by
      have h₁ := Nat.mul_le_mul_left p qn.two_le
      have h₂ := Nat.mul_le_mul_left (p*q) rn.two_le
      have h₃ := pn.pos
      omega
    exact Nat.not_prime_of_dvd_of_lt hd pn.two_le hh
  · exact (Nat.squarefree_mul hpq_r).mpr ⟨(Nat.squarefree_mul hpq).mpr ⟨pn.squarefree,qn.squarefree⟩,rn.squarefree⟩
  · intro t ht
    rw [Nat.primeFactors_mul (Nat.mul_ne_zero pn.ne_zero qn.ne_zero) rn.ne_zero,
      Nat.primeFactors_mul pn.ne_zero qn.ne_zero, pn.primeFactors, qn.primeFactors,
      rn.primeFactors, Finset.mem_union, Finset.mem_union] at ht
    simp only [Finset.mem_singleton] at ht
    apply Nat.mod_eq_zero_of_dvd
    rw [hpoly, Nat.add_sub_cancel]
    rcases ht with (rfl|rfl)|rfl
    · refine ⟨6*(36*m^2+11*m+1),?_⟩
      have he : p-1 = 6*m := by simp [p]
      rw [he]
      ring
    · refine ⟨3*(36*m^2+11*m+1),?_⟩
      have he : q-1 = 12*m := by simp [q]
      rw [he]
      ring
    · refine ⟨2*(36*m^2+11*m+1),?_⟩
      have he : r-1 = 18*m := by simp [r]
      rw [he]
      ring

end CarmichaelNumbersDag.ChernickUniversalTripleAdapter

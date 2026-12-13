import AgrawalCyclotomicDag.Specs
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Prime.Defs

open scoped Classical

namespace AgrawalCyclotomicDag.OddPrimesSatisfyAgrawalCongruenceWitness

open AgrawalCyclotomicDag.Specs

theorem primes_satisfy_agrawal_ok : AgrawalCyclotomicDag.Specs.OddPrimesSatisfyAgrawalCongruenceWitnessSpec := by
  intro p r hp hp3 hr hrp j hj
  let A : Finset ℕ := (Finset.range (p + 1)).filter (fun k => k % r = j)
  let f (k : ℕ) := if (p - k) % 2 = 0 then Nat.choose p k else p - Nat.choose p k % p
  let g (k : ℕ) := (if k = p then 1 else 0) + (if k = 0 then p - 1 else 0)
  change (∑ k ∈ A, f k) % p = _
  have hodd : p % 2 = 1 := by
    obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
    omega
  have hlocal (k : ℕ) (hk : k ∈ A) : f k ≡ g k [MOD p] := by
    have hk' : k ≤ p := by simpa [A, Nat.lt_succ_iff] using (Finset.mem_filter.mp hk).1
    by_cases htop : k = p
    · subst k
      simp [f, g, hp.ne_zero, Nat.ModEq]
    by_cases hzero : k = 0
    · subst k
      have hone : 1 % p = 1 := Nat.mod_eq_of_lt (by omega)
      simp [f, g, hodd, hone, htop, Nat.ModEq]
    have hd := Nat.mod_eq_zero_of_dvd (hp.dvd_choose_self hzero (lt_of_le_of_ne hk' htop))
    by_cases hpar : (p - k) % 2 = 0
    · simp [f, g, htop, hzero, hpar, Nat.ModEq, hd]
    · simp [f, g, htop, hzero, hpar, Nat.ModEq, hd]
  have hsum : (∑ k ∈ A, f k) ≡ (∑ k ∈ A, g k) [MOD p] := Nat.ModEq.sum hlocal
  have he : (∑ k ∈ A, g k) = (if p % r = j then 1 else 0) + (if j = 0 then p - 1 else 0) := by
    simp [g, Finset.sum_add_distrib, A, show 0 = j ↔ j = 0 from eq_comm]
  exact he ▸ hsum

end AgrawalCyclotomicDag.OddPrimesSatisfyAgrawalCongruenceWitness

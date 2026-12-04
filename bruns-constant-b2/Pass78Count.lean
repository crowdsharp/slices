import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TwinBrunSieve.TwinPrimeIntervals

namespace TwinBrunSieve.Certificate78
set_option maxRecDepth 6000
def divisors : List ℕ := [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421]
private theorem covers : ∀ d : Fin 425, d.val.Prime → d.val ∈ divisors := by decide +kernel
def testPrime (n : ℕ) := decide (2≤n) && divisors.all (fun d => decide (d=n ∨ n%d ≠ 0))
theorem testPrime_iff {p : ℕ} (hp : p ≤ 180002) : testPrime p = true ↔ p.Prime := by
  simp only [testPrime,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨h2,ha⟩
    by_contra hn
    let d := p.minFac
    have hd : d.Prime := Nat.minFac_prime (by omega)
    have hsq := Nat.minFac_sq_le_self (by omega : 0<p) hn
    have hb : d<425 := by
      by_contra hh
      have h := Nat.mul_self_le_mul_self (show 425 ≤ d by omega)
      dsimp [d] at h
      rw [pow_two] at hsq
      omega
    have hdd := Nat.minFac_dvd p
    rcases ha d (covers ⟨d,hb⟩ hd) with he|he
    · exact hn (he ▸ hd)
    · exact he (Nat.mod_eq_zero_of_dvd hdd)
  · intro pp
    refine ⟨pp.two_le,?_⟩
    intro d hd
    have hall : divisors.all (fun n => decide (2 ≤ n)) = true := by decide
    have hh := of_decide_eq_true (List.all_eq_true.mp hall d hd)
    by_cases h : p%d=0
    · exact Or.inl ((pp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h)).resolve_left (by omega))
    · exact Or.inr h

end TwinBrunSieve.Certificate78

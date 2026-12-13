import LehmerTotientDag.Specs
import Mathlib.Tactic.IntervalCases

namespace LehmerTotientDag.ThreePrimeFactorsOddLehmerGate

open Specs

theorem three_factors_odd_lehmer_gate_ok : ThreePrimeFactorsOddLehmerGateSpec := by
  intro he hpp hsp htail n hn hmod
  by_cases hsmall : n ≤ 14
  · interval_cases n <;> revert hmod <;> decide
  by_contra hp
  have hn15 : 15 ≤ n := by omega
  have hodd : n % 2 = 1 := by
    by_contra! h
    exact he n (by omega) (by omega) hmod
  have hnp : ¬ ∃ p k : ℕ, Nat.Prime p ∧ 2 ≤ k ∧ n = p ^ k := by
    rintro ⟨p, k, hprime, hk, rfl⟩
    exact hpp p k hprime hk hmod
  have hns : ¬ ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p < q ∧ n = p * q := by
    rintro ⟨p, q, hprime, hq, hpq, rfl⟩
    exact hsp p q hprime hq hpq hmod
  exact htail n hn15 hodd hp hnp hns hmod

#print axioms three_factors_odd_lehmer_gate_ok

end LehmerTotientDag.ThreePrimeFactorsOddLehmerGate

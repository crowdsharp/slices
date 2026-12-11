import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Primality

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Certified Count of Decimal Repunit Primes R_p = (10^p − 1)/9 (R₂, R₁₉, R₂₃, …) (`decimal-repunit-primes-certified-count`):
    Lower bound on the count of rigorously proved decimal repunit primes. -/
def target_prop (C : ℝ) : Prop :=
  0 < C ∧ C ≤ 11 ∧
  C ≤ ((((Finset.Icc 2 25).filter (fun p => Nat.Prime ((10 ^ p - 1) / 9)))).card : ℝ)

end SharpBounds

namespace SharpBounds
private theorem prime52579 : Nat.Prime 52579 := by
  primality (cert := .witnesses [ .lucas { root := 2, primeFactors := [2, 3, 23, 127] } ])

private theorem prime333667 : Nat.Prime 333667 := by
  primality (cert := .witnesses [ .lucas { root := 2, primeFactors := [2, 3, 37, 167] } ])

private theorem prime1111111111111111111 : Nat.Prime 1111111111111111111 := by
  primality (cert := .witnesses [ .lucas { root := 3, primeFactors := [2, 3, 5, 7, 11, 13, 19, 37, 52579, 333667] } ]) [prime52579, prime333667]

private theorem prime4093 : Nat.Prime 4093 := by
  primality (cert := .witnesses [ .lucas { root := 2, primeFactors := [2, 3, 11, 31] } ])

private theorem prime8779 : Nat.Prime 8779 := by
  primality (cert := .witnesses [ .lucas { root := 11, primeFactors := [2, 3, 7, 11, 19] } ])

private theorem prime21649 : Nat.Prime 21649 := by
  primality (cert := .witnesses [ .lucas { root := 14, primeFactors := [2, 3, 11, 41] } ])

private theorem prime513239 : Nat.Prime 513239 := by
  primality (cert := .witnesses [ .lucas { root := 11, primeFactors := [2, 11, 41, 569] } ])

private theorem prime11111111111111111111111 : Nat.Prime 11111111111111111111111 := by
  primality (cert := .witnesses [ .lucas { root := 11, primeFactors := [2, 5, 11, 23, 4093, 8779, 21649, 513239] } ]) [prime4093, prime8779, prime21649, prime513239]

theorem target_bound : target_prop (3) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  let S : Finset ℕ := {2,19,23}
  have hc : S.card = 3 := by decide
  have h : 3 ≤ ((Finset.Icc 2 25).filter (fun p => Nat.Prime ((10 ^ p - 1) / 9))).card := by
    refine hc.ge.trans (Finset.card_le_card ?_)
    intro p hp
    simp [S] at hp
    rcases hp with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨by decide, by norm_num⟩
    · exact Finset.mem_filter.mpr ⟨by decide, prime1111111111111111111⟩
    · exact Finset.mem_filter.mpr ⟨by decide, prime11111111111111111111111⟩
  exact_mod_cast h
end SharpBounds

#print axioms SharpBounds.target_bound

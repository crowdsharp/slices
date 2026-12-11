import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Primality
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Interval.Finset.Nat

open scoped Classical

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification — Factorial Cutoff N vs. Distinct Certified Factorial Primes n! ± 1 (1 ≤ n ≤ N) (`pareto-factorial-prime-horizon-vs-certified-prime-values`):
    2D factorial index horizon N ∈ {4, 7, 14} vs. exact count of distinct prime values n! ± 1. -/
def factPrimeValues (N : ℕ) : ℕ :=
  (((Finset.Icc 1 N).image (fun n => Nat.factorial n + 1) ∪
    (Finset.Icc 1 N).image (fun n => Nat.factorial n - 1)).filter Nat.Prime).card

noncomputable def pareto_pred (x y : ℝ) : Prop :=
  4 ≤ x ∧ 5 ≤ y ∧
  ((4 ≤ x ∧ y ≤ (factPrimeValues 4 : ℝ)) ∨
   (7 ≤ x ∧ y ≤ (factPrimeValues 7 : ℝ)) ∨
   (14 ≤ x ∧ y ≤ (factPrimeValues 14 : ℝ)))

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto
private theorem prime39916801 : Nat.Prime 39916801 := by
  primality (cert := .witnesses [ .lucas { root := 26, primeFactors := [2, 3, 5, 7, 11] } ])

private theorem prime4518883 : Nat.Prime 4518883 := by
  primality (cert := .witnesses [ .lucas { root := 2, primeFactors := [2, 3, 67, 1249] } ]) [(show Nat.Prime 1249 by norm_num)]

private theorem prime479001599 : Nat.Prime 479001599 := by
  primality (cert := .witnesses [ .lucas { root := 13, primeFactors := [2, 53, 4518883] } ]) [prime4518883]

private theorem prime431575699 : Nat.Prime 431575699 := by
  primality (cert := .witnesses [ .lucas { root := 10, primeFactors := [2, 3, 97, 347, 2137] } ]) [(show Nat.Prime 2137 by norm_num)]

private theorem prime87178291199 : Nat.Prime 87178291199 := by
  primality (cert := .witnesses [ .lucas { root := 17, primeFactors := [2, 101, 431575699] } ]) [prime431575699]

private theorem factorialPrimeCount : 10 ≤
    (((Finset.Icc 1 14).image (fun n => Nat.factorial n + 1) ∪
      (Finset.Icc 1 14).image (fun n => Nat.factorial n - 1)).filter Nat.Prime).card := by
  let S : Finset ℕ := {2, 3, 7, 5, 23, 719, 5039, 39916801, 479001599, 87178291199}
  have hc : S.card = 10 := by decide
  refine hc.ge.trans (Finset.card_le_card ?_)
  intro n hn
  simp [S] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Finset.mem_filter.mpr
      ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨1,by decide,rfl⟩)),by norm_num⟩
  · exact Finset.mem_filter.mpr
      ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨2,by decide,rfl⟩)),by norm_num⟩
  · exact Finset.mem_filter.mpr
      ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨3,by decide,rfl⟩)),by norm_num⟩
  · exact Finset.mem_filter.mpr
      ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨3,by decide,rfl⟩)),by norm_num⟩
  · exact Finset.mem_filter.mpr
      ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨4,by decide,rfl⟩)),by norm_num⟩
  · exact Finset.mem_filter.mpr
      ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨6,by decide,rfl⟩)),by norm_num⟩
  · exact Finset.mem_filter.mpr
      ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨7,by decide,rfl⟩)),by norm_num⟩
  · exact Finset.mem_filter.mpr
      ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨11,by decide,rfl⟩)),prime39916801⟩
  · exact Finset.mem_filter.mpr
      ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨12,by decide,rfl⟩)),prime479001599⟩
  · exact Finset.mem_filter.mpr
      ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨14,by decide,rfl⟩)),prime87178291199⟩

theorem target_point : pareto_pred (14) (10) := by
  refine ⟨by norm_num, by norm_num, Or.inr (Or.inr ⟨le_rfl, ?_⟩)⟩
  exact_mod_cast factorialPrimeCount
end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point

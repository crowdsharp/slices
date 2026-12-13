import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

namespace SharpBounds

/-- Minimum Prime Count in Oppermann's Lower Half-Interval (n(n − 1), n²) for 2 ≤ n ≤ 50 (`min_{2 <= n <= 50} |{n*(n-1) < p < n^2 : Prime(p)}| >= C  (0 -> sharp 1)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n ∈ Finset.Icc 2 50, C ≤ ((((Finset.Icc (n * (n - 1) + 1) (n ^ 2 - 1)).filter Nat.Prime).card : ℕ) : ℝ)

end SharpBounds
namespace SharpBounds
/-- A prime in the lower half-interval for each n from 2 through 50. -/
private def primeTable : Array ℕ := #[
  3, 7, 13, 23, 31, 43, 59,
  73, 97, 113, 137, 157, 191, 211,
  241, 277, 307, 347, 383, 421, 463,
  509, 557, 601, 653, 709, 757, 821,
  877, 937, 997, 1061, 1123, 1193, 1277,
  1361, 1409, 1483, 1567, 1657, 1723, 1811,
  1901, 1987, 2081, 2179, 2267, 2357, 2459
]

private def lowerPrime (n : ℕ) : ℕ := primeTable.getD (n - 2) 0

theorem lower_half_count : ∀ n ∈ Finset.Icc 2 50, 1 ≤ ((Finset.Icc (n * (n - 1) + 1) (n ^ 2 - 1)).filter Nat.Prime).card := by
  intro n hn
  refine Finset.card_pos.mpr ⟨lowerPrime n, ?_⟩
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
  interval_cases n <;> norm_num [lowerPrime, primeTable, Finset.mem_filter, Finset.mem_Icc]

theorem target_bound : target_pred 1 := by
  intro n hn
  exact_mod_cast lower_half_count n hn
end SharpBounds
#print axioms SharpBounds.target_bound

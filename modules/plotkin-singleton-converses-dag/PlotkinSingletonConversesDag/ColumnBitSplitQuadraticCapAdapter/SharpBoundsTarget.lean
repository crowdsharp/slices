import PlotkinSingletonConversesDag.Specs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace PlotkinSingletonConversesDag.ColumnBitSplitQuadraticCapAdapter

theorem col_bit_split_cap_ok : Specs.ColumnBitSplitQuadraticCapAdapterSpec := by
  intro M z hz
  have hbase : 4 * z * (M - z) ≤ M ^ 2 := by
    zify [hz]
    nlinarith only [sq_nonneg ((M : ℤ) - 2 * (z : ℤ))]
  by_cases he : M % 2 = 0
  · simpa [he] using hbase
  · rw [if_neg he]
    have hn : (M : ℤ) - 2 * (z : ℤ) ≠ 0 := by omega
    have hpos : (1 : ℤ) ≤ ((M : ℤ) - 2 * (z : ℤ)) ^ 2 := by
      have hh := sq_pos_of_ne_zero hn
      omega
    have hodd : 4 * z * (M - z) + 1 ≤ M ^ 2 := by
      zify [hz]
      nlinarith only [hpos]
    omega

#print axioms col_bit_split_cap_ok
end PlotkinSingletonConversesDag.ColumnBitSplitQuadraticCapAdapter

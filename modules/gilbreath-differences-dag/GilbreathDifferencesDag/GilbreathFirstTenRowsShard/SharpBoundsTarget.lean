import GilbreathDifferencesDag.Specs
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace GilbreathDifferencesDag.GilbreathFirstTenRowsShard


private lemma row0_col0 : Specs.gilbreathRow 0 0 = 2 := by
  change Nat.nth Nat.Prime 0 = 2
  have hc : Nat.count Nat.Prime 2 = 0 := by decide
  simpa only [hc] using Nat.nth_count (by decide : Nat.Prime 2)


private lemma row0_col1 : Specs.gilbreathRow 0 1 = 3 := by
  change Nat.nth Nat.Prime 1 = 3
  have hc : Nat.count Nat.Prime 3 = 1 := by decide
  simpa only [hc] using Nat.nth_count (by decide : Nat.Prime 3)


private lemma row0_col2 : Specs.gilbreathRow 0 2 = 5 := by
  change Nat.nth Nat.Prime 2 = 5
  have hc : Nat.count Nat.Prime 5 = 2 := by decide
  simpa only [hc] using Nat.nth_count (by decide : Nat.Prime 5)


private lemma row0_col3 : Specs.gilbreathRow 0 3 = 7 := by
  change Nat.nth Nat.Prime 3 = 7
  have hc : Nat.count Nat.Prime 7 = 3 := by decide
  simpa only [hc] using Nat.nth_count (by decide : Nat.Prime 7)


private lemma row0_col4 : Specs.gilbreathRow 0 4 = 11 := by
  change Nat.nth Nat.Prime 4 = 11
  have hc : Nat.count Nat.Prime 11 = 4 := by decide
  simpa only [hc] using Nat.nth_count (by decide : Nat.Prime 11)


private lemma row0_col5 : Specs.gilbreathRow 0 5 = 13 := by
  change Nat.nth Nat.Prime 5 = 13
  have hc : Nat.count Nat.Prime 13 = 5 := by decide
  simpa only [hc] using Nat.nth_count (by decide : Nat.Prime 13)


private lemma row0_col6 : Specs.gilbreathRow 0 6 = 17 := by
  change Nat.nth Nat.Prime 6 = 17
  have hc : Nat.count Nat.Prime 17 = 6 := by decide
  simpa only [hc] using Nat.nth_count (by decide : Nat.Prime 17)


private lemma row0_col7 : Specs.gilbreathRow 0 7 = 19 := by
  change Nat.nth Nat.Prime 7 = 19
  have hc : Nat.count Nat.Prime 19 = 7 := by decide
  simpa only [hc] using Nat.nth_count (by decide : Nat.Prime 19)


private lemma row0_col8 : Specs.gilbreathRow 0 8 = 23 := by
  change Nat.nth Nat.Prime 8 = 23
  have hc : Nat.count Nat.Prime 23 = 8 := by decide
  simpa only [hc] using Nat.nth_count (by decide : Nat.Prime 23)


private lemma row0_col9 : Specs.gilbreathRow 0 9 = 29 := by
  change Nat.nth Nat.Prime 9 = 29
  have hc : Nat.count Nat.Prime 29 = 9 := by decide
  simpa only [hc] using Nat.nth_count (by decide : Nat.Prime 29)


private lemma row0_col10 : Specs.gilbreathRow 0 10 = 31 := by
  change Nat.nth Nat.Prime 10 = 31
  have hc : Nat.count Nat.Prime 31 = 10 := by decide
  simpa only [hc] using Nat.nth_count (by decide : Nat.Prime 31)


private lemma row1_col0 : Specs.gilbreathRow 1 0 = 1 := by
  change Int.natAbs ((Specs.gilbreathRow 0 1 : ℤ) -
    (Specs.gilbreathRow 0 0 : ℤ)) = 1
  rw [row0_col1, row0_col0]
  decide


private lemma row1_col1 : Specs.gilbreathRow 1 1 = 2 := by
  change Int.natAbs ((Specs.gilbreathRow 0 2 : ℤ) -
    (Specs.gilbreathRow 0 1 : ℤ)) = 2
  rw [row0_col2, row0_col1]
  decide


private lemma row1_col2 : Specs.gilbreathRow 1 2 = 2 := by
  change Int.natAbs ((Specs.gilbreathRow 0 3 : ℤ) -
    (Specs.gilbreathRow 0 2 : ℤ)) = 2
  rw [row0_col3, row0_col2]
  decide


private lemma row1_col3 : Specs.gilbreathRow 1 3 = 4 := by
  change Int.natAbs ((Specs.gilbreathRow 0 4 : ℤ) -
    (Specs.gilbreathRow 0 3 : ℤ)) = 4
  rw [row0_col4, row0_col3]
  decide


private lemma row1_col4 : Specs.gilbreathRow 1 4 = 2 := by
  change Int.natAbs ((Specs.gilbreathRow 0 5 : ℤ) -
    (Specs.gilbreathRow 0 4 : ℤ)) = 2
  rw [row0_col5, row0_col4]
  decide


private lemma row1_col5 : Specs.gilbreathRow 1 5 = 4 := by
  change Int.natAbs ((Specs.gilbreathRow 0 6 : ℤ) -
    (Specs.gilbreathRow 0 5 : ℤ)) = 4
  rw [row0_col6, row0_col5]
  decide


private lemma row1_col6 : Specs.gilbreathRow 1 6 = 2 := by
  change Int.natAbs ((Specs.gilbreathRow 0 7 : ℤ) -
    (Specs.gilbreathRow 0 6 : ℤ)) = 2
  rw [row0_col7, row0_col6]
  decide


private lemma row1_col7 : Specs.gilbreathRow 1 7 = 4 := by
  change Int.natAbs ((Specs.gilbreathRow 0 8 : ℤ) -
    (Specs.gilbreathRow 0 7 : ℤ)) = 4
  rw [row0_col8, row0_col7]
  decide


private lemma row1_col8 : Specs.gilbreathRow 1 8 = 6 := by
  change Int.natAbs ((Specs.gilbreathRow 0 9 : ℤ) -
    (Specs.gilbreathRow 0 8 : ℤ)) = 6
  rw [row0_col9, row0_col8]
  decide


private lemma row1_col9 : Specs.gilbreathRow 1 9 = 2 := by
  change Int.natAbs ((Specs.gilbreathRow 0 10 : ℤ) -
    (Specs.gilbreathRow 0 9 : ℤ)) = 2
  rw [row0_col10, row0_col9]
  decide


private lemma row2_col0 : Specs.gilbreathRow 2 0 = 1 := by
  change Int.natAbs ((Specs.gilbreathRow 1 1 : ℤ) -
    (Specs.gilbreathRow 1 0 : ℤ)) = 1
  rw [row1_col1, row1_col0]
  decide


private lemma row2_col1 : Specs.gilbreathRow 2 1 = 0 := by
  change Int.natAbs ((Specs.gilbreathRow 1 2 : ℤ) -
    (Specs.gilbreathRow 1 1 : ℤ)) = 0
  rw [row1_col2, row1_col1]
  decide


private lemma row2_col2 : Specs.gilbreathRow 2 2 = 2 := by
  change Int.natAbs ((Specs.gilbreathRow 1 3 : ℤ) -
    (Specs.gilbreathRow 1 2 : ℤ)) = 2
  rw [row1_col3, row1_col2]
  decide


private lemma row2_col3 : Specs.gilbreathRow 2 3 = 2 := by
  change Int.natAbs ((Specs.gilbreathRow 1 4 : ℤ) -
    (Specs.gilbreathRow 1 3 : ℤ)) = 2
  rw [row1_col4, row1_col3]
  decide


private lemma row2_col4 : Specs.gilbreathRow 2 4 = 2 := by
  change Int.natAbs ((Specs.gilbreathRow 1 5 : ℤ) -
    (Specs.gilbreathRow 1 4 : ℤ)) = 2
  rw [row1_col5, row1_col4]
  decide


private lemma row2_col5 : Specs.gilbreathRow 2 5 = 2 := by
  change Int.natAbs ((Specs.gilbreathRow 1 6 : ℤ) -
    (Specs.gilbreathRow 1 5 : ℤ)) = 2
  rw [row1_col6, row1_col5]
  decide


private lemma row2_col6 : Specs.gilbreathRow 2 6 = 2 := by
  change Int.natAbs ((Specs.gilbreathRow 1 7 : ℤ) -
    (Specs.gilbreathRow 1 6 : ℤ)) = 2
  rw [row1_col7, row1_col6]
  decide


private lemma row2_col7 : Specs.gilbreathRow 2 7 = 2 := by
  change Int.natAbs ((Specs.gilbreathRow 1 8 : ℤ) -
    (Specs.gilbreathRow 1 7 : ℤ)) = 2
  rw [row1_col8, row1_col7]
  decide


private lemma row2_col8 : Specs.gilbreathRow 2 8 = 4 := by
  change Int.natAbs ((Specs.gilbreathRow 1 9 : ℤ) -
    (Specs.gilbreathRow 1 8 : ℤ)) = 4
  rw [row1_col9, row1_col8]
  decide


private lemma row3_col0 : Specs.gilbreathRow 3 0 = 1 := by
  change Int.natAbs ((Specs.gilbreathRow 2 1 : ℤ) -
    (Specs.gilbreathRow 2 0 : ℤ)) = 1
  rw [row2_col1, row2_col0]
  decide


private lemma row3_col1 : Specs.gilbreathRow 3 1 = 2 := by
  change Int.natAbs ((Specs.gilbreathRow 2 2 : ℤ) -
    (Specs.gilbreathRow 2 1 : ℤ)) = 2
  rw [row2_col2, row2_col1]
  decide


private lemma row3_col2 : Specs.gilbreathRow 3 2 = 0 := by
  change Int.natAbs ((Specs.gilbreathRow 2 3 : ℤ) -
    (Specs.gilbreathRow 2 2 : ℤ)) = 0
  rw [row2_col3, row2_col2]
  decide


private lemma row3_col3 : Specs.gilbreathRow 3 3 = 0 := by
  change Int.natAbs ((Specs.gilbreathRow 2 4 : ℤ) -
    (Specs.gilbreathRow 2 3 : ℤ)) = 0
  rw [row2_col4, row2_col3]
  decide


private lemma row3_col4 : Specs.gilbreathRow 3 4 = 0 := by
  change Int.natAbs ((Specs.gilbreathRow 2 5 : ℤ) -
    (Specs.gilbreathRow 2 4 : ℤ)) = 0
  rw [row2_col5, row2_col4]
  decide


private lemma row3_col5 : Specs.gilbreathRow 3 5 = 0 := by
  change Int.natAbs ((Specs.gilbreathRow 2 6 : ℤ) -
    (Specs.gilbreathRow 2 5 : ℤ)) = 0
  rw [row2_col6, row2_col5]
  decide


private lemma row3_col6 : Specs.gilbreathRow 3 6 = 0 := by
  change Int.natAbs ((Specs.gilbreathRow 2 7 : ℤ) -
    (Specs.gilbreathRow 2 6 : ℤ)) = 0
  rw [row2_col7, row2_col6]
  decide


private lemma row3_col7 : Specs.gilbreathRow 3 7 = 2 := by
  change Int.natAbs ((Specs.gilbreathRow 2 8 : ℤ) -
    (Specs.gilbreathRow 2 7 : ℤ)) = 2
  rw [row2_col8, row2_col7]
  decide


private lemma row4_col0 : Specs.gilbreathRow 4 0 = 1 := by
  change Int.natAbs ((Specs.gilbreathRow 3 1 : ℤ) -
    (Specs.gilbreathRow 3 0 : ℤ)) = 1
  rw [row3_col1, row3_col0]
  decide


private lemma row4_col1 : Specs.gilbreathRow 4 1 = 2 := by
  change Int.natAbs ((Specs.gilbreathRow 3 2 : ℤ) -
    (Specs.gilbreathRow 3 1 : ℤ)) = 2
  rw [row3_col2, row3_col1]
  decide


private lemma row4_col2 : Specs.gilbreathRow 4 2 = 0 := by
  change Int.natAbs ((Specs.gilbreathRow 3 3 : ℤ) -
    (Specs.gilbreathRow 3 2 : ℤ)) = 0
  rw [row3_col3, row3_col2]
  decide


private lemma row4_col3 : Specs.gilbreathRow 4 3 = 0 := by
  change Int.natAbs ((Specs.gilbreathRow 3 4 : ℤ) -
    (Specs.gilbreathRow 3 3 : ℤ)) = 0
  rw [row3_col4, row3_col3]
  decide


private lemma row4_col4 : Specs.gilbreathRow 4 4 = 0 := by
  change Int.natAbs ((Specs.gilbreathRow 3 5 : ℤ) -
    (Specs.gilbreathRow 3 4 : ℤ)) = 0
  rw [row3_col5, row3_col4]
  decide


private lemma row4_col5 : Specs.gilbreathRow 4 5 = 0 := by
  change Int.natAbs ((Specs.gilbreathRow 3 6 : ℤ) -
    (Specs.gilbreathRow 3 5 : ℤ)) = 0
  rw [row3_col6, row3_col5]
  decide


private lemma row4_col6 : Specs.gilbreathRow 4 6 = 2 := by
  change Int.natAbs ((Specs.gilbreathRow 3 7 : ℤ) -
    (Specs.gilbreathRow 3 6 : ℤ)) = 2
  rw [row3_col7, row3_col6]
  decide


private lemma row5_col0 : Specs.gilbreathRow 5 0 = 1 := by
  change Int.natAbs ((Specs.gilbreathRow 4 1 : ℤ) -
    (Specs.gilbreathRow 4 0 : ℤ)) = 1
  rw [row4_col1, row4_col0]
  decide


private lemma row5_col1 : Specs.gilbreathRow 5 1 = 2 := by
  change Int.natAbs ((Specs.gilbreathRow 4 2 : ℤ) -
    (Specs.gilbreathRow 4 1 : ℤ)) = 2
  rw [row4_col2, row4_col1]
  decide


private lemma row5_col2 : Specs.gilbreathRow 5 2 = 0 := by
  change Int.natAbs ((Specs.gilbreathRow 4 3 : ℤ) -
    (Specs.gilbreathRow 4 2 : ℤ)) = 0
  rw [row4_col3, row4_col2]
  decide


private lemma row5_col3 : Specs.gilbreathRow 5 3 = 0 := by
  change Int.natAbs ((Specs.gilbreathRow 4 4 : ℤ) -
    (Specs.gilbreathRow 4 3 : ℤ)) = 0
  rw [row4_col4, row4_col3]
  decide


private lemma row5_col4 : Specs.gilbreathRow 5 4 = 0 := by
  change Int.natAbs ((Specs.gilbreathRow 4 5 : ℤ) -
    (Specs.gilbreathRow 4 4 : ℤ)) = 0
  rw [row4_col5, row4_col4]
  decide


private lemma row5_col5 : Specs.gilbreathRow 5 5 = 2 := by
  change Int.natAbs ((Specs.gilbreathRow 4 6 : ℤ) -
    (Specs.gilbreathRow 4 5 : ℤ)) = 2
  rw [row4_col6, row4_col5]
  decide


private lemma row6_col0 : Specs.gilbreathRow 6 0 = 1 := by
  change Int.natAbs ((Specs.gilbreathRow 5 1 : ℤ) -
    (Specs.gilbreathRow 5 0 : ℤ)) = 1
  rw [row5_col1, row5_col0]
  decide


private lemma row6_col1 : Specs.gilbreathRow 6 1 = 2 := by
  change Int.natAbs ((Specs.gilbreathRow 5 2 : ℤ) -
    (Specs.gilbreathRow 5 1 : ℤ)) = 2
  rw [row5_col2, row5_col1]
  decide


private lemma row6_col2 : Specs.gilbreathRow 6 2 = 0 := by
  change Int.natAbs ((Specs.gilbreathRow 5 3 : ℤ) -
    (Specs.gilbreathRow 5 2 : ℤ)) = 0
  rw [row5_col3, row5_col2]
  decide


private lemma row6_col3 : Specs.gilbreathRow 6 3 = 0 := by
  change Int.natAbs ((Specs.gilbreathRow 5 4 : ℤ) -
    (Specs.gilbreathRow 5 3 : ℤ)) = 0
  rw [row5_col4, row5_col3]
  decide


private lemma row6_col4 : Specs.gilbreathRow 6 4 = 2 := by
  change Int.natAbs ((Specs.gilbreathRow 5 5 : ℤ) -
    (Specs.gilbreathRow 5 4 : ℤ)) = 2
  rw [row5_col5, row5_col4]
  decide


private lemma row7_col0 : Specs.gilbreathRow 7 0 = 1 := by
  change Int.natAbs ((Specs.gilbreathRow 6 1 : ℤ) -
    (Specs.gilbreathRow 6 0 : ℤ)) = 1
  rw [row6_col1, row6_col0]
  decide


private lemma row7_col1 : Specs.gilbreathRow 7 1 = 2 := by
  change Int.natAbs ((Specs.gilbreathRow 6 2 : ℤ) -
    (Specs.gilbreathRow 6 1 : ℤ)) = 2
  rw [row6_col2, row6_col1]
  decide


private lemma row7_col2 : Specs.gilbreathRow 7 2 = 0 := by
  change Int.natAbs ((Specs.gilbreathRow 6 3 : ℤ) -
    (Specs.gilbreathRow 6 2 : ℤ)) = 0
  rw [row6_col3, row6_col2]
  decide


private lemma row7_col3 : Specs.gilbreathRow 7 3 = 2 := by
  change Int.natAbs ((Specs.gilbreathRow 6 4 : ℤ) -
    (Specs.gilbreathRow 6 3 : ℤ)) = 2
  rw [row6_col4, row6_col3]
  decide


private lemma row8_col0 : Specs.gilbreathRow 8 0 = 1 := by
  change Int.natAbs ((Specs.gilbreathRow 7 1 : ℤ) -
    (Specs.gilbreathRow 7 0 : ℤ)) = 1
  rw [row7_col1, row7_col0]
  decide


private lemma row8_col1 : Specs.gilbreathRow 8 1 = 2 := by
  change Int.natAbs ((Specs.gilbreathRow 7 2 : ℤ) -
    (Specs.gilbreathRow 7 1 : ℤ)) = 2
  rw [row7_col2, row7_col1]
  decide


private lemma row8_col2 : Specs.gilbreathRow 8 2 = 2 := by
  change Int.natAbs ((Specs.gilbreathRow 7 3 : ℤ) -
    (Specs.gilbreathRow 7 2 : ℤ)) = 2
  rw [row7_col3, row7_col2]
  decide


private lemma row9_col0 : Specs.gilbreathRow 9 0 = 1 := by
  change Int.natAbs ((Specs.gilbreathRow 8 1 : ℤ) -
    (Specs.gilbreathRow 8 0 : ℤ)) = 1
  rw [row8_col1, row8_col0]
  decide


private lemma row9_col1 : Specs.gilbreathRow 9 1 = 0 := by
  change Int.natAbs ((Specs.gilbreathRow 8 2 : ℤ) -
    (Specs.gilbreathRow 8 1 : ℤ)) = 0
  rw [row8_col2, row8_col1]
  decide


private lemma row10_col0 : Specs.gilbreathRow 10 0 = 1 := by
  change Int.natAbs ((Specs.gilbreathRow 9 1 : ℤ) -
    (Specs.gilbreathRow 9 0 : ℤ)) = 1
  rw [row9_col1, row9_col0]
  decide

theorem gilbreath_first_ten_rows_ok : GilbreathDifferencesDag.Specs.GilbreathFirstTenRowsShardSpec := by
  intro m h₁ h₂
  interval_cases m
  · exact row1_col0
  · exact row2_col0
  · exact row3_col0
  · exact row4_col0
  · exact row5_col0
  · exact row6_col0
  · exact row7_col0
  · exact row8_col0
  · exact row9_col0
  · exact row10_col0

end GilbreathDifferencesDag.GilbreathFirstTenRowsShard

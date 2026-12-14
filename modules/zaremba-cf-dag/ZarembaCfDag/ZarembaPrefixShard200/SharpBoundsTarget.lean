import ZarembaCfDag.Specs
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.IntervalCases

namespace ZarembaCfDag.ZarembaPrefixShard200

private def value (R : List ℕ) (i : ℕ) : ℕ := R[i]?.getD 0

private lemma certified_chain (q a L : ℕ) (R : List ℕ)
    (h : 1 ≤ a ∧ a < q ∧ value R 0 = q ∧ value R 1 = a ∧ value R L = 1 ∧ value R (L+1) = 0)
    (step : ∀ i : Fin L, 0 < value R (i.val+1) ∧ 1 ≤ value R i.val / value R (i.val+1) ∧
      value R i.val / value R (i.val+1) ≤ 5 ∧ value R (i.val+2) = value R i.val % value R (i.val+1)) :
    Specs.HasZarembaFiveWitness q := by
  obtain ⟨h1,hq,h0,ha,hL,hE⟩ := h
  exact ⟨a,L,value R,h1,hq,h0,ha,hL,hE,fun i hi => step ⟨i,hi⟩⟩

private theorem range_2 (q : ℕ) (hl : 2 ≤ q)
    (hu : q ≤ 9) : Specs.HasZarembaFiveWitness q := by
  interval_cases q
  · exact certified_chain 2 1 1 [2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 3 1 1 [3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 4 1 1 [4, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 5 1 1 [5, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 6 5 2 [6, 5, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 7 2 2 [7, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 8 3 3 [8, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 9 2 2 [9, 2, 1, 0] (by decide +kernel) (by decide +kernel)

private theorem range_10 (q : ℕ) (hl : 10 ≤ q)
    (hu : q ≤ 17) : Specs.HasZarembaFiveWitness q := by
  interval_cases q
  · exact certified_chain 10 3 2 [10, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 11 2 2 [11, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 12 5 3 [12, 5, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 13 3 2 [13, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 14 3 3 [14, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 15 4 3 [15, 4, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 16 3 2 [16, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 17 3 3 [17, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)

private theorem range_18 (q : ℕ) (hl : 18 ≤ q)
    (hu : q ≤ 25) : Specs.HasZarembaFiveWitness q := by
  interval_cases q
  · exact certified_chain 18 5 4 [18, 5, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 19 4 3 [19, 4, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 20 9 3 [20, 9, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 21 4 2 [21, 4, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 22 5 3 [22, 5, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 23 4 3 [23, 4, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 24 5 3 [24, 5, 4, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 25 7 4 [25, 7, 4, 3, 1, 0] (by decide +kernel) (by decide +kernel)

private theorem range_26 (q : ℕ) (hl : 26 ≤ q)
    (hu : q ≤ 33) : Specs.HasZarembaFiveWitness q := by
  interval_cases q
  · exact certified_chain 26 5 2 [26, 5, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 27 5 3 [27, 5, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 28 5 4 [28, 5, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 29 5 3 [29, 5, 4, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 30 7 3 [30, 7, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 31 7 3 [31, 7, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 32 7 4 [32, 7, 4, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 33 7 4 [33, 7, 5, 2, 1, 0] (by decide +kernel) (by decide +kernel)

private theorem range_34 (q : ℕ) (hl : 34 ≤ q)
    (hu : q ≤ 41) : Specs.HasZarembaFiveWitness q := by
  interval_cases q
  · exact certified_chain 34 9 4 [34, 9, 7, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 35 6 3 [35, 6, 5, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 36 11 4 [36, 11, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 37 7 3 [37, 7, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 38 7 3 [38, 7, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 39 7 4 [39, 7, 4, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 40 7 4 [40, 7, 5, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 41 9 4 [41, 9, 5, 4, 1, 0] (by decide +kernel) (by decide +kernel)

private theorem range_42 (q : ℕ) (hl : 42 ≤ q)
    (hu : q ≤ 49) : Specs.HasZarembaFiveWitness q := by
  interval_cases q
  · exact certified_chain 42 11 4 [42, 11, 9, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 43 8 4 [43, 8, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 44 13 5 [44, 13, 5, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 45 8 5 [45, 8, 5, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 46 11 3 [46, 11, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 47 9 3 [47, 9, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 48 11 4 [48, 11, 4, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 49 9 3 [49, 9, 4, 1, 0] (by decide +kernel) (by decide +kernel)

private theorem range_50 (q : ℕ) (hl : 50 ≤ q)
    (hu : q ≤ 57) : Specs.HasZarembaFiveWitness q := by
  interval_cases q
  · exact certified_chain 50 9 4 [50, 9, 5, 4, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 51 11 5 [51, 11, 7, 4, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 52 9 4 [52, 9, 7, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 53 10 3 [53, 10, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 54 17 4 [54, 17, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 55 12 5 [55, 12, 7, 5, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 56 13 3 [56, 13, 4, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 57 10 4 [57, 10, 7, 3, 1, 0] (by decide +kernel) (by decide +kernel)

private theorem range_58 (q : ℕ) (hl : 58 ≤ q)
    (hu : q ≤ 65) : Specs.HasZarembaFiveWitness q := by
  interval_cases q
  · exact certified_chain 58 11 4 [58, 11, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 59 11 4 [59, 11, 4, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 60 11 3 [60, 11, 5, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 61 11 4 [61, 11, 6, 5, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 62 11 5 [62, 11, 7, 4, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 63 11 5 [63, 11, 8, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 64 11 4 [64, 11, 9, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 65 12 4 [65, 12, 5, 2, 1, 0] (by decide +kernel) (by decide +kernel)

private theorem range_66 (q : ℕ) (hl : 66 ≤ q)
    (hu : q ≤ 73) : Specs.HasZarembaFiveWitness q := by
  interval_cases q
  · exact certified_chain 66 25 6 [66, 25, 16, 9, 7, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 67 12 5 [67, 12, 7, 5, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 68 13 3 [68, 13, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 69 13 3 [69, 13, 4, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 70 13 5 [70, 13, 5, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 71 15 5 [71, 15, 11, 4, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 72 17 3 [72, 17, 4, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 73 13 6 [73, 13, 8, 5, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)

private theorem range_74 (q : ℕ) (hl : 74 ≤ q)
    (hu : q ≤ 81) : Specs.HasZarembaFiveWitness q := by
  interval_cases q
  · exact certified_chain 74 13 4 [74, 13, 9, 4, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 75 13 4 [75, 13, 10, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 76 13 4 [76, 13, 11, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 77 16 4 [77, 16, 13, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 78 17 5 [78, 17, 10, 7, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 79 14 5 [79, 14, 9, 5, 4, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 80 17 5 [80, 17, 12, 5, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 81 14 5 [81, 14, 11, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)

private theorem range_82 (q : ℕ) (hl : 82 ≤ q)
    (hu : q ≤ 89) : Specs.HasZarembaFiveWitness q := by
  interval_cases q
  · exact certified_chain 82 17 5 [82, 17, 14, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 83 16 3 [83, 16, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 84 19 5 [84, 19, 8, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 85 16 3 [85, 16, 5, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 86 15 5 [86, 15, 11, 4, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 87 16 4 [87, 16, 7, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 88 17 4 [88, 17, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 89 16 5 [89, 16, 9, 7, 2, 1, 0] (by decide +kernel) (by decide +kernel)

private theorem range_90 (q : ℕ) (hl : 90 ≤ q)
    (hu : q ≤ 97) : Specs.HasZarembaFiveWitness q := by
  interval_cases q
  · exact certified_chain 90 17 4 [90, 17, 5, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 91 16 4 [91, 16, 11, 5, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 92 17 4 [92, 17, 7, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 93 16 4 [93, 16, 13, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 94 33 6 [94, 33, 28, 5, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 95 17 5 [95, 17, 10, 7, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 96 17 5 [96, 17, 11, 6, 5, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 97 17 5 [97, 17, 12, 5, 2, 1, 0] (by decide +kernel) (by decide +kernel)

private theorem range_98 (q : ℕ) (hl : 98 ≤ q)
    (hu : q ≤ 105) : Specs.HasZarembaFiveWitness q := by
  interval_cases q
  · exact certified_chain 98 17 4 [98, 17, 13, 4, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 99 17 5 [99, 17, 14, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 100 19 4 [100, 19, 5, 4, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 101 18 6 [101, 18, 11, 7, 4, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 102 19 5 [102, 19, 7, 5, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 103 18 6 [103, 18, 13, 5, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 104 27 5 [104, 27, 23, 4, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 105 22 5 [105, 22, 17, 5, 2, 1, 0] (by decide +kernel) (by decide +kernel)

private theorem range_106 (q : ℕ) (hl : 106 ≤ q)
    (hu : q ≤ 113) : Specs.HasZarembaFiveWitness q := by
  interval_cases q
  · exact certified_chain 106 19 6 [106, 19, 11, 8, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 107 19 6 [107, 19, 12, 7, 5, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 108 23 5 [108, 23, 16, 7, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 109 19 5 [109, 19, 14, 5, 4, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 110 19 5 [110, 19, 15, 4, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 111 19 4 [111, 19, 16, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 112 31 7 [112, 31, 19, 12, 7, 5, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 113 21 6 [113, 21, 8, 5, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)

private theorem range_114 (q : ℕ) (hl : 114 ≤ q)
    (hu : q ≤ 121) : Specs.HasZarembaFiveWitness q := by
  interval_cases q
  · exact certified_chain 114 25 6 [114, 25, 14, 11, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 115 22 4 [115, 22, 5, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 116 25 6 [116, 25, 16, 9, 7, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 117 20 5 [117, 20, 17, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 118 21 7 [118, 21, 13, 8, 5, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 119 22 4 [119, 22, 9, 4, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 120 23 5 [120, 23, 5, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 121 21 4 [121, 21, 16, 5, 1, 0] (by decide +kernel) (by decide +kernel)

private theorem range_122 (q : ℕ) (hl : 122 ≤ q)
    (hu : q ≤ 129) : Specs.HasZarembaFiveWitness q := by
  interval_cases q
  · exact certified_chain 122 21 4 [122, 21, 17, 4, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 123 22 5 [123, 22, 13, 9, 4, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 124 23 5 [124, 23, 9, 5, 4, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 125 23 4 [125, 23, 10, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 126 55 5 [126, 55, 16, 7, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 127 22 5 [127, 22, 17, 5, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 128 23 5 [128, 23, 13, 10, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 129 23 6 [129, 23, 14, 9, 5, 4, 1, 0] (by decide +kernel) (by decide +kernel)

private theorem range_130 (q : ℕ) (hl : 130 ≤ q)
    (hu : q ≤ 137) : Specs.HasZarembaFiveWitness q := by
  interval_cases q
  · exact certified_chain 130 27 5 [130, 27, 22, 5, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 131 23 5 [131, 23, 16, 7, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 132 23 5 [132, 23, 17, 6, 5, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 133 23 6 [133, 23, 18, 5, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 134 23 5 [134, 23, 19, 4, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 135 26 3 [135, 26, 5, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 136 25 5 [136, 25, 11, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 137 24 5 [137, 24, 17, 7, 3, 1, 0] (by decide +kernel) (by decide +kernel)

private theorem range_138 (q : ℕ) (hl : 138 ≤ q)
    (hu : q ≤ 145) : Specs.HasZarembaFiveWitness q := by
  interval_cases q
  · exact certified_chain 138 31 5 [138, 31, 14, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 139 24 5 [139, 24, 19, 5, 4, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 140 27 4 [140, 27, 5, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 141 25 6 [141, 25, 16, 9, 7, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 142 31 7 [142, 31, 18, 13, 5, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 143 25 6 [143, 25, 18, 7, 4, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 144 31 6 [144, 31, 20, 11, 9, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 145 26 6 [145, 26, 15, 11, 4, 3, 1, 0] (by decide +kernel) (by decide +kernel)

private theorem range_146 (q : ℕ) (hl : 146 ≤ q)
    (hu : q ≤ 153) : Specs.HasZarembaFiveWitness q := by
  interval_cases q
  · exact certified_chain 146 25 4 [146, 25, 21, 4, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 147 41 6 [147, 41, 24, 17, 7, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 148 31 5 [148, 31, 24, 7, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 149 26 6 [149, 26, 19, 7, 5, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 150 29 4 [150, 29, 5, 4, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 151 26 4 [151, 26, 21, 5, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 152 27 6 [152, 27, 17, 10, 7, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 153 29 6 [153, 29, 8, 5, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)

private theorem range_154 (q : ℕ) (hl : 154 ≤ q)
    (hu : q ≤ 161) : Specs.HasZarembaFiveWitness q := by
  interval_cases q
  · exact certified_chain 154 27 6 [154, 27, 19, 8, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 155 32 5 [155, 32, 27, 5, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 156 29 6 [156, 29, 11, 7, 4, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 157 27 5 [157, 27, 22, 5, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 158 27 5 [158, 27, 23, 4, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 159 35 5 [159, 35, 19, 16, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 160 33 6 [160, 33, 28, 5, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 161 29 5 [161, 29, 16, 13, 3, 1, 0] (by decide +kernel) (by decide +kernel)

private theorem range_162 (q : ℕ) (hl : 162 ≤ q)
    (hu : q ≤ 169) : Specs.HasZarembaFiveWitness q := by
  interval_cases q
  · exact certified_chain 162 29 6 [162, 29, 17, 12, 5, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 163 28 6 [163, 28, 23, 5, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 164 31 4 [164, 31, 9, 4, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 165 29 5 [165, 29, 20, 9, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 166 29 7 [166, 29, 21, 8, 5, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 167 30 5 [167, 30, 17, 13, 4, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 168 29 5 [168, 29, 23, 6, 5, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 169 29 5 [169, 29, 24, 5, 4, 1, 0] (by decide +kernel) (by decide +kernel)

private theorem range_170 (q : ℕ) (hl : 170 ≤ q)
    (hu : q ≤ 177) : Specs.HasZarembaFiveWitness q := by
  interval_cases q
  · exact certified_chain 170 39 6 [170, 39, 14, 11, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 171 37 7 [171, 37, 23, 14, 9, 5, 4, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 172 31 6 [172, 31, 17, 14, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 173 30 5 [173, 30, 23, 7, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 174 31 7 [174, 31, 19, 12, 7, 5, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 175 31 6 [175, 31, 20, 11, 9, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 176 41 5 [176, 41, 12, 5, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 177 31 5 [177, 31, 22, 9, 4, 1, 0] (by decide +kernel) (by decide +kernel)

private theorem range_178 (q : ℕ) (hl : 178 ≤ q)
    (hu : q ≤ 185) : Specs.HasZarembaFiveWitness q := by
  interval_cases q
  · exact certified_chain 178 37 5 [178, 37, 30, 7, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 179 31 5 [179, 31, 24, 7, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 180 41 6 [180, 41, 16, 9, 7, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 181 31 4 [181, 31, 26, 5, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 182 41 6 [182, 41, 18, 5, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 183 32 6 [183, 32, 23, 9, 5, 4, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 184 33 6 [184, 33, 19, 14, 5, 4, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 185 32 6 [185, 32, 25, 7, 4, 3, 1, 0] (by decide +kernel) (by decide +kernel)

private theorem range_186 (q : ℕ) (hl : 186 ≤ q)
    (hu : q ≤ 193) : Specs.HasZarembaFiveWitness q := by
  interval_cases q
  · exact certified_chain 186 35 4 [186, 35, 11, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 187 32 5 [187, 32, 27, 5, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 188 33 5 [188, 33, 23, 10, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 189 34 6 [189, 34, 19, 15, 4, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 190 41 7 [190, 41, 26, 15, 11, 4, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 191 33 6 [191, 33, 26, 7, 5, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 192 37 4 [192, 37, 7, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 193 33 6 [193, 33, 28, 5, 3, 2, 1, 0] (by decide +kernel) (by decide +kernel)

private theorem range_194 (q : ℕ) (hl : 194 ≤ q)
    (hu : q ≤ 200) : Specs.HasZarembaFiveWitness q := by
  interval_cases q
  · exact certified_chain 194 35 5 [194, 35, 19, 16, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 195 34 6 [195, 34, 25, 9, 7, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 196 37 5 [196, 37, 11, 4, 3, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 197 35 6 [197, 35, 22, 13, 9, 4, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 198 37 5 [198, 37, 13, 11, 2, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 199 34 5 [199, 34, 29, 5, 4, 1, 0] (by decide +kernel) (by decide +kernel)
  · exact certified_chain 200 53 6 [200, 53, 41, 12, 5, 2, 1, 0] (by decide +kernel) (by decide +kernel)

theorem zaremba_prefix_200_ok : Specs.ZarembaPrefixShard200Spec := by
  intro q hl hu
  by_cases hm : q ≤ 105
  · by_cases hm : q ≤ 57
    · by_cases hm : q ≤ 33
      · by_cases hm : q ≤ 17
        · by_cases hm : q ≤ 9
          · exact range_2 q (by omega) (by omega)
          · exact range_10 q (by omega) (by omega)
        · by_cases hm : q ≤ 25
          · exact range_18 q (by omega) (by omega)
          · exact range_26 q (by omega) (by omega)
      · by_cases hm : q ≤ 49
        · by_cases hm : q ≤ 41
          · exact range_34 q (by omega) (by omega)
          · exact range_42 q (by omega) (by omega)
        · exact range_50 q (by omega) (by omega)
    · by_cases hm : q ≤ 81
      · by_cases hm : q ≤ 73
        · by_cases hm : q ≤ 65
          · exact range_58 q (by omega) (by omega)
          · exact range_66 q (by omega) (by omega)
        · exact range_74 q (by omega) (by omega)
      · by_cases hm : q ≤ 97
        · by_cases hm : q ≤ 89
          · exact range_82 q (by omega) (by omega)
          · exact range_90 q (by omega) (by omega)
        · exact range_98 q (by omega) (by omega)
  · by_cases hm : q ≤ 153
    · by_cases hm : q ≤ 129
      · by_cases hm : q ≤ 121
        · by_cases hm : q ≤ 113
          · exact range_106 q (by omega) (by omega)
          · exact range_114 q (by omega) (by omega)
        · exact range_122 q (by omega) (by omega)
      · by_cases hm : q ≤ 145
        · by_cases hm : q ≤ 137
          · exact range_130 q (by omega) (by omega)
          · exact range_138 q (by omega) (by omega)
        · exact range_146 q (by omega) (by omega)
    · by_cases hm : q ≤ 177
      · by_cases hm : q ≤ 169
        · by_cases hm : q ≤ 161
          · exact range_154 q (by omega) (by omega)
          · exact range_162 q (by omega) (by omega)
        · exact range_170 q (by omega) (by omega)
      · by_cases hm : q ≤ 193
        · by_cases hm : q ≤ 185
          · exact range_178 q (by omega) (by omega)
          · exact range_186 q (by omega) (by omega)
        · exact range_194 q (by omega) (by omega)

end ZarembaCfDag.ZarembaPrefixShard200

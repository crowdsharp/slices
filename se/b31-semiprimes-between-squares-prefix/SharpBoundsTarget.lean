import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Verified prefix `[1, C]` where every `(n², (n+1)²)` contains a `P₂` number (`1 < m`, `Ω(m) ≤ 2`). -/
def target_pred (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ C →
    ∃ m : ℕ, n ^ 2 < m ∧ m < (n + 1) ^ 2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2

end SharpBounds

namespace SharpBounds
private theorem primeBetween (n m : ℕ) (hl : n ^ 2 < m) (hu : m < (n + 1) ^ 2) (hp : m.Prime) :
    ∃ m : ℕ, n ^ 2 < m ∧ m < (n + 1) ^ 2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  refine ⟨m, hl, hu, hp.one_lt, ?_⟩
  simp [Nat.primeFactorsList_prime hp]

set_option maxHeartbeats 1200000 in
private theorem squares1 (n : ℕ) (hn : 1 ≤ n) (hu : n ≤ 25) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · exact primeBetween 1 2 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 2 5 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 3 11 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 4 17 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 5 29 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 6 37 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 7 53 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 8 67 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 9 83 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 10 101 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 11 127 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 12 149 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 13 173 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 14 197 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 15 227 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 16 257 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 17 293 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 18 331 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 19 367 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 20 401 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 21 443 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 22 487 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 23 541 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 24 577 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 25 631 (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 1200000 in
private theorem squares26 (n : ℕ) (hn : 26 ≤ n) (hu : n ≤ 50) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · exact primeBetween 26 677 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 27 733 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 28 787 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 29 853 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 30 907 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 31 967 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 32 1031 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 33 1091 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 34 1163 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 35 1229 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 36 1297 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 37 1373 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 38 1447 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 39 1523 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 40 1601 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 41 1693 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 42 1777 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 43 1861 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 44 1949 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 45 2027 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 46 2129 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 47 2213 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 48 2309 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 49 2411 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 50 2503 (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 1200000 in
private theorem squares51 (n : ℕ) (hn : 51 ≤ n) (hu : n ≤ 75) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · exact primeBetween 51 2609 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 52 2707 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 53 2819 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 54 2917 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 55 3037 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 56 3137 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 57 3251 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 58 3371 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 59 3491 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 60 3607 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 61 3727 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 62 3847 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 63 3989 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 64 4099 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 65 4229 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 66 4357 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 67 4493 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 68 4637 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 69 4783 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 70 4903 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 71 5051 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 72 5189 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 73 5333 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 74 5477 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 75 5639 (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 1200000 in
private theorem squares76 (n : ℕ) (hn : 76 ≤ n) (hu : n ≤ 100) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · exact primeBetween 76 5779 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 77 5939 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 78 6089 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 79 6247 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 80 6421 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 81 6563 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 82 6733 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 83 6899 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 84 7057 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 85 7229 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 86 7411 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 87 7573 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 88 7753 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 89 7927 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 90 8101 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 91 8287 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 92 8467 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 93 8663 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 94 8837 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 95 9029 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 96 9221 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 97 9413 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 98 9613 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 99 9803 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 100 10007 (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 1200000 in
private theorem squares101 (n : ℕ) (hn : 101 ≤ n) (hu : n ≤ 125) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · exact primeBetween 101 10211 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 102 10427 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 103 10613 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 104 10831 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 105 11027 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 106 11239 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 107 11467 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 108 11677 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 109 11887 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 110 12101 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 111 12323 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 112 12547 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 113 12781 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 114 13001 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 115 13229 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 116 13457 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 117 13691 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 118 13931 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 119 14173 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 120 14401 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 121 14653 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 122 14887 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 123 15131 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 124 15377 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 125 15629 (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 1200000 in
private theorem squares126 (n : ℕ) (hn : 126 ≤ n) (hu : n ≤ 150) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · exact primeBetween 126 15877 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 127 16139 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 128 16411 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 129 16649 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 130 16901 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 131 17167 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 132 17431 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 133 17707 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 134 17957 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 135 18229 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 136 18503 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 137 18773 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 138 19051 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 139 19333 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 140 19603 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 141 19889 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 142 20173 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 143 20477 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 144 20743 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 145 21031 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 146 21317 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 147 21611 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 148 21911 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 149 22229 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 150 22501 (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 1200000 in
private theorem squares151 (n : ℕ) (hn : 151 ≤ n) (hu : n ≤ 175) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · exact primeBetween 151 22807 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 152 23117 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 153 23417 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 154 23719 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 155 24029 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 156 24337 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 157 24659 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 158 24967 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 159 25301 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 160 25601 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 161 25931 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 162 26249 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 163 26573 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 164 26903 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 165 27239 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 166 27581 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 167 27893 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 168 28229 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 169 28571 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 170 28901 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 171 29243 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 172 29587 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 173 29947 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 174 30293 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 175 30631 (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 1200000 in
private theorem squares176 (n : ℕ) (hn : 176 ≤ n) (hu : n ≤ 200) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · exact primeBetween 176 30977 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 177 31333 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 178 31687 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 179 32051 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 180 32401 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 181 32771 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 182 33149 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 183 33493 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 184 33857 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 185 34231 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 186 34603 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 187 34981 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 188 35353 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 189 35729 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 190 36107 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 191 36493 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 192 36871 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 193 37253 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 194 37643 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 195 38039 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 196 38431 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 197 38821 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 198 39209 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 199 39607 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 200 40009 (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 1200000 in
private theorem squares201 (n : ℕ) (hn : 201 ≤ n) (hu : n ≤ 225) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · exact primeBetween 201 40423 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 202 40813 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 203 41213 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 204 41617 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 205 42043 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 206 42437 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 207 42853 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 208 43271 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 209 43691 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 210 44101 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 211 44531 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 212 44953 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 213 45377 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 214 45817 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 215 46229 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 216 46663 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 217 47093 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 218 47527 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 219 47963 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 220 48407 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 221 48847 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 222 49297 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 223 49739 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 224 50177 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 225 50627 (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 1200000 in
private theorem squares226 (n : ℕ) (hn : 226 ≤ n) (hu : n ≤ 250) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · exact primeBetween 226 51109 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 227 51539 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 228 51991 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 229 52453 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 230 52901 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 231 53377 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 232 53831 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 233 54293 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 234 54767 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 235 55229 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 236 55697 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 237 56171 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 238 56659 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 239 57131 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 240 57601 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 241 58099 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 242 58567 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 243 59051 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 244 59539 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 245 60029 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 246 60521 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 247 61027 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 248 61507 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 249 62003 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 250 62501 (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 1200000 in
private theorem squares251 (n : ℕ) (hn : 251 ≤ n) (hu : n ≤ 275) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · exact primeBetween 251 63029 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 252 63521 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 253 64013 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 254 64553 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 255 65027 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 256 65537 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 257 66067 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 258 66569 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 259 67103 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 260 67601 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 261 68141 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 262 68659 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 263 69191 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 264 69697 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 265 70229 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 266 70769 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 267 71293 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 268 71837 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 269 72367 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 270 72901 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 271 73453 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 272 73999 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 273 74531 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 274 75079 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 275 75629 (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 1200000 in
private theorem squares276 (n : ℕ) (hn : 276 ≤ n) (hu : n ≤ 300) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · exact primeBetween 276 76207 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 277 76733 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 278 77291 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 279 77849 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 280 78401 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 281 78977 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 282 79531 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 283 80107 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 284 80657 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 285 81233 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 286 81799 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 287 82373 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 288 82963 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 289 83537 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 290 84121 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 291 84691 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 292 85297 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 293 85853 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 294 86441 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 295 87037 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 296 87623 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 297 88211 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 298 88807 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 299 89413 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 300 90001 (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 1200000 in
private theorem squares301 (n : ℕ) (hn : 301 ≤ n) (hu : n ≤ 325) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · exact primeBetween 301 90617 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 302 91229 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 303 91811 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 304 92419 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 305 93047 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 306 93637 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 307 94253 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 308 94873 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 309 95483 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 310 96137 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 311 96731 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 312 97367 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 313 97973 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 314 98597 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 315 99233 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 316 99859 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 317 100493 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 318 101141 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 319 101771 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 320 102407 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 321 103043 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 322 103687 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 323 104347 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 324 104987 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 325 105649 (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 1200000 in
private theorem squares326 (n : ℕ) (hn : 326 ≤ n) (hu : n ≤ 350) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · exact primeBetween 326 106277 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 327 106937 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 328 107599 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 329 108247 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 330 108907 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 331 109567 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 332 110233 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 333 110899 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 334 111577 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 335 112237 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 336 112901 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 337 113591 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 338 114259 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 339 114941 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 340 115601 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 341 116293 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 342 116969 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 343 117659 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 344 118343 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 345 119027 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 346 119723 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 347 120413 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 348 121123 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 349 121843 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 350 122501 (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 1200000 in
private theorem squares351 (n : ℕ) (hn : 351 ≤ n) (hu : n ≤ 375) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · exact primeBetween 351 123203 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 352 123911 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 353 124633 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 354 125329 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 355 126031 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 356 126739 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 357 127453 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 358 128173 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 359 128903 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 360 129607 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 361 130337 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 362 131059 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 363 131771 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 364 132499 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 365 133241 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 366 133963 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 367 134699 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 368 135427 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 369 136163 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 370 136943 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 371 137653 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 372 138389 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 373 139133 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 374 139883 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 375 140627 (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 1200000 in
private theorem squares376 (n : ℕ) (hn : 376 ≤ n) (hu : n ≤ 400) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · exact primeBetween 376 141397 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 377 142151 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 378 142897 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 379 143651 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 380 144407 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 381 145177 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 382 145931 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 383 146701 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 384 147457 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 385 148229 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 386 148997 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 387 149771 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 388 150551 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 389 151337 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 390 152111 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 391 152897 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 392 153689 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 393 154459 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 394 155251 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 395 156041 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 396 156817 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 397 157627 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 398 158407 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 399 159209 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 400 160001 (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 1200000 in
private theorem squares401 (n : ℕ) (hn : 401 ≤ n) (hu : n ≤ 425) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · exact primeBetween 401 160807 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 402 161611 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 403 162413 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 404 163223 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 405 164039 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 406 164837 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 407 165653 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 408 166471 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 409 167309 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 410 168109 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 411 168937 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 412 169751 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 413 170579 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 414 171401 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 415 172243 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 416 173059 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 417 173891 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 418 174737 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 419 175573 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 420 176401 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 421 177257 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 422 178091 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 423 178931 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 424 179779 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 425 180629 (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 1200000 in
private theorem squares426 (n : ℕ) (hn : 426 ≤ n) (hu : n ≤ 450) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · exact primeBetween 426 181499 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 427 182333 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 428 183191 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 429 184043 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 430 184901 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 431 185767 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 432 186629 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 433 187507 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 434 188359 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 435 189229 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 436 190097 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 437 190979 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 438 191861 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 439 192737 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 440 193601 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 441 194483 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 442 195389 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 443 196271 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 444 197137 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 445 198031 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 446 198929 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 447 199811 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 448 200713 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 449 201611 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 450 202519 (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 1200000 in
private theorem squares451 (n : ℕ) (hn : 451 ≤ n) (hu : n ≤ 475) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · exact primeBetween 451 203417 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 452 204311 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 453 205211 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 454 206123 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 455 207029 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 456 207941 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 457 208877 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 458 209767 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 459 210709 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 460 211619 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 461 212557 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 462 213449 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 463 214373 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 464 215297 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 465 216233 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 466 217157 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 467 218107 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 468 219031 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 469 219971 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 470 220901 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 471 221849 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 472 222787 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 473 223747 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 474 224677 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 475 225629 (by norm_num) (by norm_num) (by norm_num)

set_option maxHeartbeats 1200000 in
private theorem squares476 (n : ℕ) (hn : 476 ≤ n) (hu : n ≤ 500) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  interval_cases n
  · exact primeBetween 476 226601 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 477 227531 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 478 228509 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 479 229459 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 480 230431 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 481 231367 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 482 232333 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 483 233293 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 484 234259 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 485 235231 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 486 236207 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 487 237173 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 488 238151 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 489 239137 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 490 240101 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 491 241093 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 492 242069 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 493 243073 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 494 244043 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 495 245029 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 496 246017 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 497 247031 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 498 248021 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 499 249017 (by norm_num) (by norm_num) (by norm_num)
  · exact primeBetween 500 250007 (by norm_num) (by norm_num) (by norm_num)

private theorem squareWindow (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 500) :
    ∃ m : ℕ, n^2 < m ∧ m < (n+1)^2 ∧ 1 < m ∧ m.primeFactorsList.length ≤ 2 := by
  by_cases hb : n ≤ 25
  · exact squares1 n (by omega) (by omega)
  by_cases hb : n ≤ 50
  · exact squares26 n (by omega) (by omega)
  by_cases hb : n ≤ 75
  · exact squares51 n (by omega) (by omega)
  by_cases hb : n ≤ 100
  · exact squares76 n (by omega) (by omega)
  by_cases hb : n ≤ 125
  · exact squares101 n (by omega) (by omega)
  by_cases hb : n ≤ 150
  · exact squares126 n (by omega) (by omega)
  by_cases hb : n ≤ 175
  · exact squares151 n (by omega) (by omega)
  by_cases hb : n ≤ 200
  · exact squares176 n (by omega) (by omega)
  by_cases hb : n ≤ 225
  · exact squares201 n (by omega) (by omega)
  by_cases hb : n ≤ 250
  · exact squares226 n (by omega) (by omega)
  by_cases hb : n ≤ 275
  · exact squares251 n (by omega) (by omega)
  by_cases hb : n ≤ 300
  · exact squares276 n (by omega) (by omega)
  by_cases hb : n ≤ 325
  · exact squares301 n (by omega) (by omega)
  by_cases hb : n ≤ 350
  · exact squares326 n (by omega) (by omega)
  by_cases hb : n ≤ 375
  · exact squares351 n (by omega) (by omega)
  by_cases hb : n ≤ 400
  · exact squares376 n (by omega) (by omega)
  by_cases hb : n ≤ 425
  · exact squares401 n (by omega) (by omega)
  by_cases hb : n ≤ 450
  · exact squares426 n (by omega) (by omega)
  by_cases hb : n ≤ 475
  · exact squares451 n (by omega) (by omega)
  exact squares476 n (by omega) (by omega)

theorem target_bound : target_pred (500 : ℝ) := by
  refine ⟨by norm_num, ?_⟩
  intro n hn hu
  exact squareWindow n hn (by exact_mod_cast hu)
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

open Classical

namespace SharpBounds

/-- Multi-Prime Legendre Floor min_{10≤n≤50} #{n² < p < (n + 1)² : p Prime} ≥ C (Exact Minimum 4 at n = 11) (`min_{10 <= n <= 50} |{n^2 < p < (n + 1)^2 : p prime}| >= C  (2 -> sharp 4)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n ∈ Finset.Icc 10 50, C ≤ ((((Finset.Icc (n ^ 2 + 1) ((n + 1) ^ 2 - 1)).filter Nat.Prime).card : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds

private def hasFour (n : ℕ) : Prop :=
  (4 : ℝ) ≤ ((((Finset.Icc (n ^ 2 + 1) ((n + 1) ^ 2 - 1)).filter Nat.Prime).card : ℕ) : ℝ)

private theorem four (n a b c d : ℕ)
    (bounds : n ^ 2 < a ∧ a < b ∧ b < c ∧ c < d ∧ d < (n + 1) ^ 2)
    (pa : a.Prime) (pb : b.Prime) (pc : c.Prime) (pd : d.Prime) : hasFour n := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := bounds
  let S : Finset ℕ := {a,b,c,d}
  have ha : a ∉ ({b,c,d} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hb : b ∉ ({c,d} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hc : c ∉ ({d} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  have card : S.card = 4 := by
    simp [S, Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb, Finset.card_insert_of_notMem hc]
  have sub : S ⊆ (Finset.Icc (n ^ 2 + 1) ((n + 1) ^ 2 - 1)).filter Nat.Prime := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,by assumption⟩
  have h := Finset.card_le_card sub
  rw [card] at h
  unfold hasFour
  exact_mod_cast h

theorem target_bound : target_pred (4) := by
  intro n hn
  obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hn
  change hasFour n
  interval_cases n
  · exact four 10 101 103 107 109 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 11 127 131 137 139 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 12 149 151 157 163 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 13 173 179 181 191 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 14 197 199 211 223 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 15 227 229 233 239 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 16 257 263 269 271 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 17 293 307 311 313 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 18 331 337 347 349 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 19 367 373 379 383 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 20 401 409 419 421 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 21 443 449 457 461 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 22 487 491 499 503 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 23 541 547 557 563 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 24 577 587 593 599 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 25 631 641 643 647 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 26 677 683 691 701 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 27 733 739 743 751 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 28 787 797 809 811 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 29 853 857 859 863 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 30 907 911 919 929 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 31 967 971 977 983 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 32 1031 1033 1039 1049 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 33 1091 1093 1097 1103 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 34 1163 1171 1181 1187 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 35 1229 1231 1237 1249 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 36 1297 1301 1303 1307 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 37 1373 1381 1399 1409 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 38 1447 1451 1453 1459 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 39 1523 1531 1543 1549 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 40 1601 1607 1609 1613 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 41 1693 1697 1699 1709 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 42 1777 1783 1787 1789 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 43 1861 1867 1871 1873 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 44 1949 1951 1973 1979 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 45 2027 2029 2039 2053 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 46 2129 2131 2137 2141 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 47 2213 2221 2237 2239 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 48 2309 2311 2333 2339 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 49 2411 2417 2423 2437 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact four 50 2503 2521 2531 2539 (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

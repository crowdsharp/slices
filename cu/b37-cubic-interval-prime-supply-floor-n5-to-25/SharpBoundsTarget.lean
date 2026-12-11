/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under cu/b37-cubic-interval-prime-supply-floor-n5-to-25/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

open Classical

namespace SharpBounds

/-- Minimum Prime Count Strictly Between Consecutive Cubes (n³, (n+1)³) Across 5 ≤ n ≤ 25: ≥ C (`min_{5 <= n <= 25} |{p prime : n^3 < p < (n+1)^3}| >= C  (sharp min = 17 primes at n = 5)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 5 ≤ n ∧ n ≤ 25 → C ≤ ((((Finset.Icc (n ^ 3 + 1) ((n + 1) ^ 3 - 1)).filter Nat.Prime).card : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds

private theorem boundedPrimes {lo hi k : ℕ} (s : Finset ℕ)
    (hc : s.card = k) (hp : s ⊆ (Finset.Icc lo hi).filter Nat.Prime) :
    (k : ℝ) ≤ (((Finset.Icc lo hi).filter Nat.Prime).card : ℕ) := by
  have h := Finset.card_le_card hp
  rw [hc] at h
  exact_mod_cast h

private theorem boundAt5 :
    (17 : ℝ) ≤ (((Finset.Icc 126 215).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt6 :
    (17 : ℝ) ≤ (((Finset.Icc 217 342).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt7 :
    (17 : ℝ) ≤ (((Finset.Icc 344 511).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt8 :
    (17 : ℝ) ≤ (((Finset.Icc 513 728).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt9 :
    (17 : ℝ) ≤ (((Finset.Icc 730 999).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt10 :
    (17 : ℝ) ≤ (((Finset.Icc 1001 1330).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt11 :
    (17 : ℝ) ≤ (((Finset.Icc 1332 1727).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt12 :
    (17 : ℝ) ≤ (((Finset.Icc 1729 2196).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt13 :
    (17 : ℝ) ≤ (((Finset.Icc 2198 2743).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt14 :
    (17 : ℝ) ≤ (((Finset.Icc 2745 3374).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803, 2819, 2833, 2837, 2843, 2851, 2857, 2861, 2879}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt15 :
    (17 : ℝ) ≤ (((Finset.Icc 3376 4095).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {3389, 3391, 3407, 3413, 3433, 3449, 3457, 3461, 3463, 3467, 3469, 3491, 3499, 3511, 3517, 3527, 3529}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt16 :
    (17 : ℝ) ≤ (((Finset.Icc 4097 4912).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {4099, 4111, 4127, 4129, 4133, 4139, 4153, 4157, 4159, 4177, 4201, 4211, 4217, 4219, 4229, 4231, 4241}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt17 :
    (17 : ℝ) ≤ (((Finset.Icc 4914 5831).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {4919, 4931, 4933, 4937, 4943, 4951, 4957, 4967, 4969, 4973, 4987, 4993, 4999, 5003, 5009, 5011, 5021}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt18 :
    (17 : ℝ) ≤ (((Finset.Icc 5833 6858).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {5839, 5843, 5849, 5851, 5857, 5861, 5867, 5869, 5879, 5881, 5897, 5903, 5923, 5927, 5939, 5953, 5981}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt19 :
    (17 : ℝ) ≤ (((Finset.Icc 6860 7999).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {6863, 6869, 6871, 6883, 6899, 6907, 6911, 6917, 6947, 6949, 6959, 6961, 6967, 6971, 6977, 6983, 6991}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt20 :
    (17 : ℝ) ≤ (((Finset.Icc 8001 9260).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {8009, 8011, 8017, 8039, 8053, 8059, 8069, 8081, 8087, 8089, 8093, 8101, 8111, 8117, 8123, 8147, 8161}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt21 :
    (17 : ℝ) ≤ (((Finset.Icc 9262 10647).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {9277, 9281, 9283, 9293, 9311, 9319, 9323, 9337, 9341, 9343, 9349, 9371, 9377, 9391, 9397, 9403, 9413}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt22 :
    (17 : ℝ) ≤ (((Finset.Icc 10649 12166).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {10651, 10657, 10663, 10667, 10687, 10691, 10709, 10711, 10723, 10729, 10733, 10739, 10753, 10771, 10781, 10789, 10799}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt23 :
    (17 : ℝ) ≤ (((Finset.Icc 12168 13823).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {12197, 12203, 12211, 12227, 12239, 12241, 12251, 12253, 12263, 12269, 12277, 12281, 12289, 12301, 12323, 12329, 12343}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt24 :
    (17 : ℝ) ≤ (((Finset.Icc 13825 15624).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {13829, 13831, 13841, 13859, 13873, 13877, 13879, 13883, 13901, 13903, 13907, 13913, 13921, 13931, 13933, 13963, 13967}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt25 :
    (17 : ℝ) ≤ (((Finset.Icc 15626 17575).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {15629, 15641, 15643, 15647, 15649, 15661, 15667, 15671, 15679, 15683, 15727, 15731, 15733, 15737, 15739, 15749, 15761}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

theorem target_bound : target_pred 17 := by
  intro n hn
  rcases hn with ⟨hlo, hhi⟩
  interval_cases n
  · exact boundAt5
  · exact boundAt6
  · exact boundAt7
  · exact boundAt8
  · exact boundAt9
  · exact boundAt10
  · exact boundAt11
  · exact boundAt12
  · exact boundAt13
  · exact boundAt14
  · exact boundAt15
  · exact boundAt16
  · exact boundAt17
  · exact boundAt18
  · exact boundAt19
  · exact boundAt20
  · exact boundAt21
  · exact boundAt22
  · exact boundAt23
  · exact boundAt24
  · exact boundAt25

end SharpBounds

#print axioms SharpBounds.target_bound

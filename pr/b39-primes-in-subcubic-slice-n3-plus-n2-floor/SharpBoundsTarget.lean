/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pr/b39-primes-in-subcubic-slice-n3-plus-n2-floor/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

open Classical

namespace SharpBounds

/-- Sub-Cubic Short-Slice Prime Floor: Every [n³, n³ + n²] (5 ≤ n ≤ 25) Contains ≥ C Primes (`min_{5 <= n <= 25} |{p in [n^3, n^3 + n^2] : p prime}| >= C  (sharp min = 5 primes at n = 5: [125, 150])`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 5 ≤ n ∧ n ≤ 25 → C ≤ ((((Finset.Icc (n ^ 3) (n ^ 3 + n ^ 2)).filter Nat.Prime).card : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds

private theorem boundedPrimes {lo hi k : ℕ} (s : Finset ℕ)
    (hc : s.card = k) (hp : s ⊆ (Finset.Icc lo hi).filter Nat.Prime) :
    (k : ℝ) ≤ (((Finset.Icc lo hi).filter Nat.Prime).card : ℕ) := by
  have h := Finset.card_le_card hp
  rw [hc] at h
  exact_mod_cast h

private theorem boundAt5 :
    (5 : ℝ) ≤ (((Finset.Icc 125 150).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {127, 131, 137, 139, 149}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt6 :
    (5 : ℝ) ≤ (((Finset.Icc 216 252).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {223, 227, 229, 233, 239}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt7 :
    (5 : ℝ) ≤ (((Finset.Icc 343 392).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {347, 349, 353, 359, 367}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt8 :
    (5 : ℝ) ≤ (((Finset.Icc 512 576).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {521, 523, 541, 547, 557}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt9 :
    (5 : ℝ) ≤ (((Finset.Icc 729 810).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {733, 739, 743, 751, 757}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt10 :
    (5 : ℝ) ≤ (((Finset.Icc 1000 1100).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {1009, 1013, 1019, 1021, 1031}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt11 :
    (5 : ℝ) ≤ (((Finset.Icc 1331 1452).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {1361, 1367, 1373, 1381, 1399}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt12 :
    (5 : ℝ) ≤ (((Finset.Icc 1728 1872).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {1733, 1741, 1747, 1753, 1759}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt13 :
    (5 : ℝ) ≤ (((Finset.Icc 2197 2366).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {2203, 2207, 2213, 2221, 2237}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt14 :
    (5 : ℝ) ≤ (((Finset.Icc 2744 2940).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {2749, 2753, 2767, 2777, 2789}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt15 :
    (5 : ℝ) ≤ (((Finset.Icc 3375 3600).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {3389, 3391, 3407, 3413, 3433}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt16 :
    (5 : ℝ) ≤ (((Finset.Icc 4096 4352).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {4099, 4111, 4127, 4129, 4133}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt17 :
    (5 : ℝ) ≤ (((Finset.Icc 4913 5202).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {4919, 4931, 4933, 4937, 4943}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt18 :
    (5 : ℝ) ≤ (((Finset.Icc 5832 6156).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {5839, 5843, 5849, 5851, 5857}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt19 :
    (5 : ℝ) ≤ (((Finset.Icc 6859 7220).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {6863, 6869, 6871, 6883, 6899}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt20 :
    (5 : ℝ) ≤ (((Finset.Icc 8000 8400).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {8009, 8011, 8017, 8039, 8053}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt21 :
    (5 : ℝ) ≤ (((Finset.Icc 9261 9702).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {9277, 9281, 9283, 9293, 9311}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt22 :
    (5 : ℝ) ≤ (((Finset.Icc 10648 11132).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {10651, 10657, 10663, 10667, 10687}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt23 :
    (5 : ℝ) ≤ (((Finset.Icc 12167 12696).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {12197, 12203, 12211, 12227, 12239}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt24 :
    (5 : ℝ) ≤ (((Finset.Icc 13824 14400).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {13829, 13831, 13841, 13859, 13873}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt25 :
    (5 : ℝ) ≤ (((Finset.Icc 15625 16250).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {15629, 15641, 15643, 15647, 15649}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

theorem target_bound : target_pred 5 := by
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

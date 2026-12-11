/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under cu/b46-cubic-subinterval-n3-plus-n2-prime-floor-n3-to-30/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

open Classical

namespace SharpBounds

/-- Sub-Cubic Short-Interval Prime Floor min_{3≤n≤30} #{n³ < p < n³ + n² : p Prime} ≥ C (Exact Minimum 2) (`min_{3 <= n <= 30} |{n^3 < p < n^3 + n^2 : p prime}| >= C  (1 -> sharp 2 at n = 3: {29, 31})`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n ∈ Finset.Icc 3 30, C ≤ ((((Finset.Icc (n ^ 3 + 1) (n ^ 3 + n ^ 2 - 1)).filter Nat.Prime).card : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds

private theorem boundedPrimes {lo hi k : ℕ} (s : Finset ℕ)
    (hc : s.card = k) (hp : s ⊆ (Finset.Icc lo hi).filter Nat.Prime) :
    (k : ℝ) ≤ (((Finset.Icc lo hi).filter Nat.Prime).card : ℕ) := by
  have h := Finset.card_le_card hp
  rw [hc] at h
  exact_mod_cast h

private theorem boundAt3 :
    (2 : ℝ) ≤ (((Finset.Icc 28 35).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {29, 31}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt4 :
    (2 : ℝ) ≤ (((Finset.Icc 65 79).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {67, 71}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt5 :
    (2 : ℝ) ≤ (((Finset.Icc 126 149).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {127, 131}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt6 :
    (2 : ℝ) ≤ (((Finset.Icc 217 251).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {223, 227}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt7 :
    (2 : ℝ) ≤ (((Finset.Icc 344 391).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {347, 349}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt8 :
    (2 : ℝ) ≤ (((Finset.Icc 513 575).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {521, 523}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt9 :
    (2 : ℝ) ≤ (((Finset.Icc 730 809).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {733, 739}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt10 :
    (2 : ℝ) ≤ (((Finset.Icc 1001 1099).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {1009, 1013}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt11 :
    (2 : ℝ) ≤ (((Finset.Icc 1332 1451).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {1361, 1367}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt12 :
    (2 : ℝ) ≤ (((Finset.Icc 1729 1871).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {1733, 1741}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt13 :
    (2 : ℝ) ≤ (((Finset.Icc 2198 2365).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {2203, 2207}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt14 :
    (2 : ℝ) ≤ (((Finset.Icc 2745 2939).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {2749, 2753}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt15 :
    (2 : ℝ) ≤ (((Finset.Icc 3376 3599).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {3389, 3391}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt16 :
    (2 : ℝ) ≤ (((Finset.Icc 4097 4351).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {4099, 4111}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt17 :
    (2 : ℝ) ≤ (((Finset.Icc 4914 5201).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {4919, 4931}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt18 :
    (2 : ℝ) ≤ (((Finset.Icc 5833 6155).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {5839, 5843}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt19 :
    (2 : ℝ) ≤ (((Finset.Icc 6860 7219).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {6863, 6869}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt20 :
    (2 : ℝ) ≤ (((Finset.Icc 8001 8399).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {8009, 8011}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt21 :
    (2 : ℝ) ≤ (((Finset.Icc 9262 9701).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {9277, 9281}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt22 :
    (2 : ℝ) ≤ (((Finset.Icc 10649 11131).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {10651, 10657}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt23 :
    (2 : ℝ) ≤ (((Finset.Icc 12168 12695).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {12197, 12203}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt24 :
    (2 : ℝ) ≤ (((Finset.Icc 13825 14399).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {13829, 13831}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt25 :
    (2 : ℝ) ≤ (((Finset.Icc 15626 16249).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {15629, 15641}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt26 :
    (2 : ℝ) ≤ (((Finset.Icc 17577 18251).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {17579, 17581}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt27 :
    (2 : ℝ) ≤ (((Finset.Icc 19684 20411).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {19687, 19697}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt28 :
    (2 : ℝ) ≤ (((Finset.Icc 21953 22735).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {21961, 21977}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt29 :
    (2 : ℝ) ≤ (((Finset.Icc 24390 25229).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {24391, 24407}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

private theorem boundAt30 :
    (2 : ℝ) ≤ (((Finset.Icc 27001 27899).filter Nat.Prime).card : ℕ) := by
  apply boundedPrimes {27011, 27017}
  · decide
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl <;>
      norm_num [Finset.mem_filter, Finset.mem_Icc]

theorem target_bound : target_pred 2 := by
  intro n hn
  rcases Finset.mem_Icc.mp hn with ⟨hlo, hhi⟩
  interval_cases n
  · exact boundAt3
  · exact boundAt4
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
  · exact boundAt26
  · exact boundAt27
  · exact boundAt28
  · exact boundAt29
  · exact boundAt30

end SharpBounds

#print axioms SharpBounds.target_bound

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ro/b31-rohribach-basis-order2-small-n100/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

namespace SharpBounds

/-- Upper bound `C` on the minimal size of an order-2 additive basis `A ⊆ [0, 100]` (`C = 17` exact). -/
def target_pred (C : ℝ) : Prop :=
  ∃ A : Finset ℕ, A ⊆ Finset.Icc 0 100 ∧ (A.card : ℝ) ≤ C ∧
    ∀ n ≤ 100, ∃ a ∈ A, ∃ b ∈ A, a + b = n

private def basis : Finset ℕ := {0, 1, 3, 4, 9, 11, 16, 20, 25, 30, 34, 39, 41, 46, 47, 49, 50}

private def representation : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | 1 => (0,1)
  | 2 => (1,1)
  | 3 => (0,3)
  | 4 => (0,4)
  | 5 => (1,4)
  | 6 => (3,3)
  | 7 => (3,4)
  | 8 => (4,4)
  | 9 => (0,9)
  | 10 => (1,9)
  | 11 => (0,11)
  | 12 => (1,11)
  | 13 => (4,9)
  | 14 => (3,11)
  | 15 => (4,11)
  | 16 => (0,16)
  | 17 => (1,16)
  | 18 => (9,9)
  | 19 => (3,16)
  | 20 => (0,20)
  | 21 => (1,20)
  | 22 => (11,11)
  | 23 => (3,20)
  | 24 => (4,20)
  | 25 => (0,25)
  | 26 => (1,25)
  | 27 => (11,16)
  | 28 => (3,25)
  | 29 => (4,25)
  | 30 => (0,30)
  | 31 => (1,30)
  | 32 => (16,16)
  | 33 => (3,30)
  | 34 => (0,34)
  | 35 => (1,34)
  | 36 => (11,25)
  | 37 => (3,34)
  | 38 => (4,34)
  | 39 => (0,39)
  | 40 => (1,39)
  | 41 => (0,41)
  | 42 => (1,41)
  | 43 => (4,39)
  | 44 => (3,41)
  | 45 => (4,41)
  | 46 => (0,46)
  | 47 => (0,47)
  | 48 => (1,47)
  | 49 => (0,49)
  | 50 => (0,50)
  | 51 => (1,50)
  | 52 => (3,49)
  | 53 => (3,50)
  | 54 => (4,50)
  | 55 => (9,46)
  | 56 => (9,47)
  | 57 => (11,46)
  | 58 => (9,49)
  | 59 => (9,50)
  | 60 => (11,49)
  | 61 => (11,50)
  | 62 => (16,46)
  | 63 => (16,47)
  | 64 => (25,39)
  | 65 => (16,49)
  | 66 => (16,50)
  | 67 => (20,47)
  | 68 => (34,34)
  | 69 => (20,49)
  | 70 => (20,50)
  | 71 => (25,46)
  | 72 => (25,47)
  | 73 => (34,39)
  | 74 => (25,49)
  | 75 => (25,50)
  | 76 => (30,46)
  | 77 => (30,47)
  | 78 => (39,39)
  | 79 => (30,49)
  | 80 => (30,50)
  | 81 => (34,47)
  | 82 => (41,41)
  | 83 => (34,49)
  | 84 => (34,50)
  | 85 => (39,46)
  | 86 => (39,47)
  | 87 => (41,46)
  | 88 => (39,49)
  | 89 => (39,50)
  | 90 => (41,49)
  | 91 => (41,50)
  | 92 => (46,46)
  | 93 => (46,47)
  | 94 => (47,47)
  | 95 => (46,49)
  | 96 => (46,50)
  | 97 => (47,50)
  | 98 => (49,49)
  | 99 => (49,50)
  | 100 => (50,50)
  | _ => (0,0)

private theorem represents (m : ℕ) (hm : m ≤ 100) :
    (representation m).1 ∈ basis ∧ (representation m).2 ∈ basis ∧
      (representation m).1 + (representation m).2 = m := by
  interval_cases m <;> decide

private theorem basisSubset : basis ⊆ Finset.Icc 0 100 := by decide

private theorem basisCard : (basis.card : ℝ) ≤ 17 := by
  have h : basis.card = 17 := by decide
  rw [h]
  norm_num

theorem target_bound : target_pred (17) := by
  refine ⟨basis, basisSubset, basisCard, ?_⟩
  intro m hm
  have h := represents m hm
  exact ⟨_,h.1,_,h.2.1,h.2.2⟩

#print axioms target_bound

end SharpBounds

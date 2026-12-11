/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/po/b36-postage-stamp-order2-basis-n60-size-upper/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

namespace SharpBounds

/-- Minimal Order-2 Additive Basis Cardinality |A| ≤ C Covering [0, 60] via A + A (`exists A subseteq [0, 60], [0, 60] subseteq A + A and |A| <= C  (sharp Hofmeister minimum |A| = 13)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ A : Finset ℕ, A ⊆ Finset.Icc 0 60 ∧ (∀ m ∈ Finset.Icc 0 60, ∃ a ∈ A, ∃ b ∈ A, a + b = m) ∧ (A.card : ℝ) ≤ C

private def basis : Finset ℕ := {0, 1, 2, 3, 7, 11, 15, 19, 23, 27, 28, 29, 30}

private def representation : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | 1 => (0,1)
  | 2 => (0,2)
  | 3 => (0,3)
  | 4 => (1,3)
  | 5 => (2,3)
  | 6 => (3,3)
  | 7 => (0,7)
  | 8 => (1,7)
  | 9 => (2,7)
  | 10 => (3,7)
  | 11 => (0,11)
  | 12 => (1,11)
  | 13 => (2,11)
  | 14 => (3,11)
  | 15 => (0,15)
  | 16 => (1,15)
  | 17 => (2,15)
  | 18 => (3,15)
  | 19 => (0,19)
  | 20 => (1,19)
  | 21 => (2,19)
  | 22 => (3,19)
  | 23 => (0,23)
  | 24 => (1,23)
  | 25 => (2,23)
  | 26 => (3,23)
  | 27 => (0,27)
  | 28 => (0,28)
  | 29 => (0,29)
  | 30 => (0,30)
  | 31 => (1,30)
  | 32 => (2,30)
  | 33 => (3,30)
  | 34 => (7,27)
  | 35 => (7,28)
  | 36 => (7,29)
  | 37 => (7,30)
  | 38 => (11,27)
  | 39 => (11,28)
  | 40 => (11,29)
  | 41 => (11,30)
  | 42 => (15,27)
  | 43 => (15,28)
  | 44 => (15,29)
  | 45 => (15,30)
  | 46 => (19,27)
  | 47 => (19,28)
  | 48 => (19,29)
  | 49 => (19,30)
  | 50 => (23,27)
  | 51 => (23,28)
  | 52 => (23,29)
  | 53 => (23,30)
  | 54 => (27,27)
  | 55 => (27,28)
  | 56 => (27,29)
  | 57 => (27,30)
  | 58 => (28,30)
  | 59 => (29,30)
  | 60 => (30,30)
  | _ => (0,0)

private theorem represents (m : ℕ) (hm : m ≤ 60) :
    (representation m).1 ∈ basis ∧ (representation m).2 ∈ basis ∧
      (representation m).1 + (representation m).2 = m := by
  interval_cases m <;> decide

private theorem basisSubset : basis ⊆ Finset.Icc 0 60 := by decide

private theorem basisCard : (basis.card : ℝ) ≤ 13 := by
  have h : basis.card = 13 := by decide
  rw [h]
  norm_num

theorem target_bound : target_pred (13) := by
  refine ⟨basis, basisSubset, ?_, basisCard⟩
  intro m hm
  have h := represents m (Finset.mem_Icc.mp hm).2
  exact ⟨_,h.1,_,h.2.1,h.2.2⟩

#print axioms target_bound

end SharpBounds

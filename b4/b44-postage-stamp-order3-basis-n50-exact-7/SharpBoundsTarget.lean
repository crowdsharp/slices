/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/po/b44-postage-stamp-order3-basis-n50-exact-7/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

namespace SharpBounds

/-- Minimal Order-3 Additive Basis Size min{|A| : A ⊆ [0, 50], [0, 50] ⊆ A + A + A} ≤ C (Hofmeister Exact 7) (`min{|A| : A subseteq [0, 50], forall n <= 50, exists a,b,c in A, a+b+c = n} <= C  (9 -> sharp 7)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ A : Finset ℕ, A ⊆ Finset.Icc 0 50 ∧ (∀ n ∈ Finset.Icc 0 50, ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, a + b + c = n) ∧ ((A.card : ℕ) : ℝ) ≤ C

private def basis : Finset ℕ := {0, 1, 3, 7, 9, 19, 24}

private def stamps : ℕ → ℕ × ℕ × ℕ
  | 0 => (0,0,0)
  | 1 => (0,0,1)
  | 2 => (0,1,1)
  | 3 => (0,0,3)
  | 4 => (0,1,3)
  | 5 => (1,1,3)
  | 6 => (0,3,3)
  | 7 => (0,0,7)
  | 8 => (0,1,7)
  | 9 => (0,0,9)
  | 10 => (0,1,9)
  | 11 => (1,1,9)
  | 12 => (0,3,9)
  | 13 => (1,3,9)
  | 14 => (0,7,7)
  | 15 => (1,7,7)
  | 16 => (0,7,9)
  | 17 => (1,7,9)
  | 18 => (0,9,9)
  | 19 => (0,0,19)
  | 20 => (0,1,19)
  | 21 => (1,1,19)
  | 22 => (0,3,19)
  | 23 => (1,3,19)
  | 24 => (0,0,24)
  | 25 => (0,1,24)
  | 26 => (0,7,19)
  | 27 => (0,3,24)
  | 28 => (0,9,19)
  | 29 => (1,9,19)
  | 30 => (3,3,24)
  | 31 => (0,7,24)
  | 32 => (1,7,24)
  | 33 => (0,9,24)
  | 34 => (1,9,24)
  | 35 => (7,9,19)
  | 36 => (3,9,24)
  | 37 => (9,9,19)
  | 38 => (0,19,19)
  | 39 => (1,19,19)
  | 40 => (7,9,24)
  | 41 => (3,19,19)
  | 42 => (9,9,24)
  | 43 => (0,19,24)
  | 44 => (1,19,24)
  | 45 => (7,19,19)
  | 46 => (3,19,24)
  | 47 => (9,19,19)
  | 48 => (0,24,24)
  | 49 => (1,24,24)
  | 50 => (7,19,24)
  | _ => (0,0,0)

private theorem represented (n : ℕ) (hn : n ≤ 50) :
    (stamps n).1 ∈ basis ∧ (stamps n).2.1 ∈ basis ∧ (stamps n).2.2 ∈ basis ∧
      (stamps n).1 + (stamps n).2.1 + (stamps n).2.2 = n := by
  interval_cases n <;> decide

theorem target_bound : target_pred (7) := by
  have hB : basis ⊆ Finset.Icc 0 50 := by decide
  have hC : basis.card = 7 := by decide
  refine ⟨basis,hB,?_,by rw [hC]; norm_num⟩
  intro n hn
  obtain ⟨ha,hb,hc,hs⟩ := represented n (Finset.mem_Icc.mp hn).2
  exact ⟨_,ha,_,hb,_,hc,hs⟩

#print axioms target_bound

end SharpBounds

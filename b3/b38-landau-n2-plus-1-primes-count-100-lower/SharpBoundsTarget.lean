/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/la/b38-landau-n2-plus-1-primes-count-100-lower/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Count of Landau Primes of the Form n² + 1 Across 1 ≤ n ≤ 100: ≥ C (`|{1 <= n <= 100 : n^2 + 1 is prime}| >= C  (exact count = 19 primes)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 1 100).filter (fun n => Nat.Prime (n ^ 2 + 1))).card : ℕ) : ℝ)

theorem target_bound : target_pred 19 := by
  unfold target_pred
  let S : Finset ℕ := {1, 2, 4, 6, 10, 14, 16, 20, 24, 26, 36, 40, 54, 56, 66, 74, 84, 90, 94}
  have incl : S ⊆ (Finset.Icc 1 100).filter (fun n : ℕ => Nat.Prime (n ^ 2 + 1)) := by
    intro n hn
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact Finset.mem_filter.mpr ⟨by norm_num [Finset.mem_Icc], by norm_num⟩
  have hc : S.card = 19 := by decide +kernel
  have h := Finset.card_le_card incl
  rw [hc] at h
  exact_mod_cast h

#print axioms target_bound

end SharpBounds

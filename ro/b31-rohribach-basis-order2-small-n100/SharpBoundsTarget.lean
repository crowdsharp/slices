/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ro/b31-rohribach-basis-order2-small-n100/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases

namespace SharpBounds

/-- Upper bound `C` on the minimal size of an order-2 additive basis `A ⊆ [0, 100]` (`C = 17` exact). -/
def target_pred (C : ℝ) : Prop :=
  ∃ A : Finset ℕ, A ⊆ Finset.Icc 0 100 ∧ (A.card : ℝ) ≤ C ∧
    ∀ n ≤ 100, ∃ a ∈ A, ∃ b ∈ A, a + b = n

private def basisList : List ℕ := [0, 1, 3, 4, 9, 11, 16, 20, 25, 30, 34, 39, 41, 46, 47, 49, 50]

private def basis : Finset ℕ := basisList.toFinset

private def represented (n : ℕ) : Bool :=
  basisList.any (fun a => basisList.any (fun b => decide (a + b = n)))

private theorem covered : (List.range 101).all represented = true := by decide +kernel

theorem target_bound : target_pred (17) := by
  refine ⟨basis, by decide, ?_, ?_⟩
  · norm_num [show basis.card = 17 from by decide]
  · intro n hn
    have h := List.all_eq_true.mp covered n (List.mem_range.mpr (by omega))
    obtain ⟨a, ha, h'⟩ := List.any_eq_true.mp h
    obtain ⟨b, hb, hab⟩ := List.any_eq_true.mp h'
    exact ⟨a, List.mem_toFinset.mpr ha, b, List.mem_toFinset.mpr hb, of_decide_eq_true hab⟩

#print axioms target_bound

end SharpBounds

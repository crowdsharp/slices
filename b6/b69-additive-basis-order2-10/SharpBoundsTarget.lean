/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ad/b69-additive-basis-order2-10/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Minimum order-2 additive basis of `{0, ..., 10}`: `∃ A, (∀ n ≤ 10, ∃ x ∈ A, ∃ y ∈ A, x + y = n) ∧ |A| ≤ C` (`C = 5`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ A : Finset ℕ, (∀ n ≤ 10, ∃ x ∈ A, ∃ y ∈ A, x + y = n) ∧ (A.card : ℝ) ≤ C

theorem target_bound : target_pred 5 := by
  let A : Finset ℕ := {0, 1, 2, 3, 7}
  have hA : A.card = 5 := by decide
  refine ⟨A, ?_, by rw [hA]; norm_num⟩
  intro n hn
  interval_cases n
  · exact ⟨0, by decide, 0, by decide, rfl⟩
  · exact ⟨0, by decide, 1, by decide, rfl⟩
  · exact ⟨0, by decide, 2, by decide, rfl⟩
  · exact ⟨0, by decide, 3, by decide, rfl⟩
  · exact ⟨1, by decide, 3, by decide, rfl⟩
  · exact ⟨2, by decide, 3, by decide, rfl⟩
  · exact ⟨3, by decide, 3, by decide, rfl⟩
  · exact ⟨0, by decide, 7, by decide, rfl⟩
  · exact ⟨1, by decide, 7, by decide, rfl⟩
  · exact ⟨2, by decide, 7, by decide, rfl⟩
  · exact ⟨3, by decide, 7, by decide, rfl⟩

#print axioms target_bound

end SharpBounds

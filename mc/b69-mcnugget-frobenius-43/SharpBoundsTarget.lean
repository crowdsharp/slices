/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mc/b69-mcnugget-frobenius-43/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- McNugget Frobenius number `g(6, 9, 20) = 43` (`C = 43`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ g : ℕ, (∀ x y z : ℕ, 6 * x + 9 * y + 20 * z ≠ g) ∧
    (∀ n : ℕ, g < n → ∃ x y z : ℕ, 6 * x + 9 * y + 20 * z = n) ∧ C ≤ (g : ℝ)

theorem target_bound : target_pred 43 := by
  refine ⟨43, ?_, ?_, by norm_num⟩
  · intro x y z he
    have hz : z ≤ 2 := by omega
    interval_cases z <;> omega
  · intro n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases h : n < 50
      · interval_cases n
        · exact ⟨1, 2, 1, rfl⟩
        · exact ⟨0, 5, 0, rfl⟩
        · exact ⟨1, 0, 2, rfl⟩
        · exact ⟨0, 3, 1, rfl⟩
        · exact ⟨2, 4, 0, rfl⟩
        · exact ⟨0, 1, 2, rfl⟩
      · obtain ⟨x, y, z, hy⟩ := ih (n - 6) (by omega) (by omega)
        exact ⟨x + 1, y, z, by omega⟩

#print axioms target_bound

end SharpBounds

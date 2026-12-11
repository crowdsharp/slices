/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/el/b31-elliptic-mordell-y2-x3-minus-2/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

namespace SharpBounds

/-- Minimal positive integral point `(x, y)` on `y² + 2 = x³` with `x ≤ C` (`C = 3` exact via `(3, 5)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ (x : ℝ) ≤ C ∧ y ^ 2 + 2 = x ^ 3

theorem coefficient_floor {C : ℝ} (h : target_pred C) : 3 ≤ C := by
  obtain ⟨x,y,hx,hy,hC,he⟩ := h
  apply (show (3:ℝ) ≤ x from by
    apply Nat.cast_le.mpr
    by_contra! h
    interval_cases x
    · omega
    · have hy' : y ≤ 2 := by
        by_contra! hn
        have h1 := Nat.pow_le_pow_left hn 2
        norm_num at h1 he
        omega
      interval_cases y <;> omega).trans hC

theorem target_bound : target_pred 3 := by
  exact ⟨3,5,by norm_num,by norm_num,by norm_num,by norm_num⟩

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds

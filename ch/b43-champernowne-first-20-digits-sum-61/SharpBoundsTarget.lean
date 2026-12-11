/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ch/b43-champernowne-first-20-digits-sum-61/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Exact Decimal Digit Sum of the First 20 Fractional Digits of Champernowne's Normal Constant C₁₀ (≥ C) (`sum_{j=1..20} d_j(0.12345678910111213141...) >= C  (50 -> sharp 61)`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let m : ℕ := 12345678910111213141
  C ≤ (((Finset.Icc 0 19).sum (fun j => (m / 10 ^ j) % 10) : ℕ) : ℝ)

private theorem digitSum :
    (∑ j ∈ Finset.Icc 0 19, (12345678910111213141 / 10 ^ j) % 10) = 61 := by
  decide +kernel

theorem target_bound : target_pred 61 := by
  unfold target_pred
  dsimp
  rw [digitSum]
  norm_num

theorem coefficient_ceiling (C : ℝ) (h : target_pred C) : C ≤ 61 := by
  unfold target_pred at h
  dsimp at h
  rw [digitSum] at h
  exact h

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds

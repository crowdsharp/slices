/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.NewtonQuadraticStepFactorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : NewtonQuadraticStepFactorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ne/newton-quadratic-step-factor/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Newton–Raphson Quadratic Error Constant |x₊ − x*| ≤ C · (M / m)(x − x*)² (`newton-quadratic-step-factor`):
    Exact sharp constant C = 1/2 in Newton's quadratic error recurrence. -/
def NewtonQuadraticStepFactorBound (C : ℝ) : Prop :=
  ∀ (M m x x_star fx dfx : ℝ),
    0 < M → 0 < m → m ≤ |dfx| →
    |fx - dfx * (x - x_star)| ≤ (M / 2) * ((x - x_star) ^ 2) →
    |(x - fx / dfx) - x_star| ≤ C * (M / m) * ((x - x_star) ^ 2)

theorem target_bound : NewtonQuadraticStepFactorBound (1/2) := by
  intro M m x x_star fx dfx hM hm hdf hr
  have hne : dfx ≠ 0 := by
    intro h
    rw [h, abs_zero] at hdf
    linarith
  have he : x - fx / dfx - x_star = -(fx - dfx * (x - x_star)) / dfx := by
    field_simp
    <;> ring
  rw [he, abs_div, abs_neg]
  have hpos := hm.trans_le hdf
  have hn : 0 ≤ (M / 2) * (x - x_star) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  calc
    _ ≤ ((M / 2) * (x - x_star) ^ 2) / |dfx| := div_le_div_of_nonneg_right hr hpos.le
    _ ≤ ((M / 2) * (x - x_star) ^ 2) / m := div_le_div_of_nonneg_left hn hm hdf
    _ = _ := by ring

theorem coefficient_floor (C : ℝ) (h : NewtonQuadraticStepFactorBound C) : (1/2 : ℝ) ≤ C := by
  have h' := h 2 1 1 0 0 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h'
  linarith

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds

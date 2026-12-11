/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.ChebyshevCubicMonicMinimaxFloor (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : ChebyshevCubicMonicMinimaxFloor (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ch/chebyshev-cubic-monic-minimax-floor/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Chebyshev Monic Cubic Minimax Norm on [−1, 1] (inf_{a,b,c} max_{x ∈ [−1,1]} |x³ + ax² + bx + c| = 1/4) (`chebyshev-cubic-monic-minimax-floor`):
    Largest constant C ≤ 1/4 such that every monic cubic achieves |x³ + ax² + bx + c| ≥ C at some x ∈ [−1, 1]. -/
def ChebyshevCubicMonicMinimaxFloor (C : ℝ) : Prop :=
  0 < C ∧
  ∀ a b c : ℝ, ∃ x : ℝ, -1 ≤ x ∧ x ≤ 1 ∧ C ≤ |x ^ 3 + a * x ^ 2 + b * x + c|

theorem target_bound : ChebyshevCubicMonicMinimaxFloor (1/4) := by
  refine ⟨by norm_num,?_⟩
  intro a b c
  by_contra! h
  have h₁ := (abs_lt.mp (h 1 (by norm_num) (by norm_num))).2
  have h₂ := (abs_lt.mp (h (1/2) (by norm_num) (by norm_num))).1
  have h₃ := (abs_lt.mp (h (-1/2) (by norm_num) (by norm_num))).2
  have h₄ := (abs_lt.mp (h (-1) (by norm_num) (by norm_num))).1
  norm_num at h₁ h₂ h₃ h₄
  linarith only [h₁,h₂,h₃,h₄]

theorem coefficient_ceiling (C : ℝ) (h : ChebyshevCubicMonicMinimaxFloor C) : C ≤ 1/4 := by
  obtain ⟨x,hx,hx',hC⟩ := h.2 0 (-3/4) 0
  refine hC.trans ?_
  rw [abs_le]
  have h₀ := mul_nonneg (show 0≤1+x by linarith) (sq_nonneg (x-1/2))
  have h₁ := mul_nonneg (show 0≤1-x by linarith) (sq_nonneg (x+1/2))
  constructor <;> nlinarith only [h₀,h₁]

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds

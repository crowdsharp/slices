/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.ChebyshevQuarticMonicMinimaxFloor (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : ChebyshevQuarticMonicMinimaxFloor (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ch/chebyshev-quartic-monic-minimax-floor/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Chebyshev Monic Quartic Minimax Norm on [−1, 1] (inf_{a,b,c,d} max_{x ∈ [−1,1]} |x⁴ + ax³ + bx² + cx + d| = 1/8) (`chebyshev-quartic-monic-minimax-floor`):
    Largest constant C ≤ 1/8 such that every monic quartic achieves |x⁴ + ax³ + bx² + cx + d| ≥ C at some x ∈ [−1, 1]. -/
def ChebyshevQuarticMonicMinimaxFloor (C : ℝ) : Prop :=
  0 < C ∧
  ∀ a b c d : ℝ, ∃ x : ℝ, -1 ≤ x ∧ x ≤ 1 ∧ C ≤ |x ^ 4 + a * x ^ 3 + b * x ^ 2 + c * x + d|

theorem target_bound : ChebyshevQuarticMonicMinimaxFloor (1/8) := by
  refine ⟨by norm_num,?_⟩
  intro a b c d
  let P (x : ℝ) := x^4+a*x^3+b*x^2+c*x+d
  let s := Real.sqrt (1/2:ℝ)
  have hs2 : s^2 = 1/2 := Real.sq_sqrt (by norm_num)
  have hs4 : s^4 = 1/4 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,hs2]; norm_num
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs1 : s ≤ 1 := by nlinarith only [hs2,hs0]
  have he : (P (-1)+P 1)/2-(P (-s)+P s)+P 0 = 1/2 := by
    dsimp [P]
    linear_combination -2*hs4 - 2*b*hs2
  change ∃ x : ℝ, -1 ≤ x ∧ x ≤ 1 ∧ 1/8 ≤ |P x|
  by_contra! h
  have h₁ := (abs_lt.mp (h 1 (by norm_num) (by norm_num))).2
  have h₂ := (abs_lt.mp (h (-1) (by norm_num) (by norm_num))).2
  have h₃ := (abs_lt.mp (h s (by linarith) hs1)).1
  have h₄ := (abs_lt.mp (h (-s) (by linarith) (by linarith))).1
  have h₅ := (abs_lt.mp (h 0 (by norm_num) (by norm_num))).2
  linarith only [h₁,h₂,h₃,h₄,h₅,he]

theorem coefficient_ceiling (C : ℝ) (h : ChebyshevQuarticMonicMinimaxFloor C) : C ≤ 1/8 := by
  obtain ⟨x,hx,hx',hC⟩ := h.2 0 (-1) 0 (1/8)
  refine hC.trans ?_
  rw [abs_le]
  have hs : x^2 ≤ 1 := by nlinarith only [mul_nonneg (show 0≤1+x by linarith) (show 0≤1-x by linarith)]
  have hz := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) (sub_nonpos.mpr hs)
  constructor <;> nlinarith only [hz,sq_nonneg (x^2-1/2)]

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.Myerson2BidderUniformOptimalRevenueBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : Myerson2BidderUniformOptimalRevenueBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/my/myerson-2bidder-uniform-optimal-revenue/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Myerson 2-Bidder i.i.d. Uniform[0, 1] Optimal Auction Revenue (Exact Reserve r★ = 1/2 Yielding 5/12) (`myerson-2bidder-uniform-optimal-revenue`):
    Smallest constant C ≥ 5/12 such that 1/3 + r² − (4/3)r³ ≤ C for all r ∈ [0, 1]. -/
def Myerson2BidderUniformOptimalRevenueBound (C : ℝ) : Prop :=
  0 < C ∧
  ∀ r : ℝ, 0 ≤ r → r ≤ 1 → (1 / 3 : ℝ) + r ^ 2 - (4 / 3 : ℝ) * r ^ 3 ≤ C

theorem target_bound : Myerson2BidderUniformOptimalRevenueBound (5/12) := by
  refine ⟨by norm_num,?_⟩
  intro r hr _
  have h : 0 ≤ (r-1/2)^2 * (4*r+1)/3 := by positivity
  have he : (5/12:ℝ)-(1/3+r^2-(4/3)*r^3)=(r-1/2)^2*(4*r+1)/3 := by ring
  linarith only [he,h]

theorem coefficient_floor (C : ℝ) (h : Myerson2BidderUniformOptimalRevenueBound C) : 5/12 ≤ C := by
  have h' := h.2 (1/2) (by norm_num) (by norm_num)
  norm_num at h' ⊢
  exact h'

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds

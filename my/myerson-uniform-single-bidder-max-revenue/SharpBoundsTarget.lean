/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.MyersonUniformSingleBidderRevenueBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : MyersonUniformSingleBidderRevenueBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/my/myerson-uniform-single-bidder-max-revenue/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Myerson Single-Bidder Uniform[0, 1] Optimal Expected Revenue (max_{r ∈ [0,1]} r(1 − r) = 1/4) (`myerson-uniform-single-bidder-max-revenue`):
    Smallest universal constant C ≥ 1/4 such that r · (1 − r) ≤ C for all r ∈ [0, 1]. -/
def MyersonUniformSingleBidderRevenueBound (C : ℝ) : Prop :=
  0 < C ∧
  ∀ r : ℝ, 0 ≤ r → r ≤ 1 → r * (1 - r) ≤ C

theorem target_bound : MyersonUniformSingleBidderRevenueBound (1/4) := by
  refine ⟨by norm_num,?_⟩
  intro r _ _
  nlinarith only [sq_nonneg (r-(1/2:ℝ))]

theorem coefficient_floor (C : ℝ) (h : MyersonUniformSingleBidderRevenueBound C) : 1/4 ≤ C := by
  have h' := h.2 (1/2) (by norm_num) (by norm_num)
  norm_num at h' ⊢
  exact h'

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds

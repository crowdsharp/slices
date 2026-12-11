import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.HalckeSmallestEulerBrickMaxEdgeBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : HalckeSmallestEulerBrickMaxEdgeBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ha/halcke-smallest-euler-brick-max-edge/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Halcke's (1719) Smallest Euler Brick (All 3 Edges + All 3 Face Diagonals Integral): Minimum Longest Edge (max(a, b, c) = C = 240) (`halcke-smallest-euler-brick-max-edge`):
    Minimum possible longest edge C = 240 of an Euler brick (integer edges and all three integer face diagonals). -/
def HalckeSmallestEulerBrickMaxEdgeBound (C : ℝ) : Prop :=
  240 ≤ C ∧
  ∃ a b c d₁ d₂ d₃ : ℕ,
    1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ (c : ℝ) ≤ C ∧
    a ^ 2 + b ^ 2 = d₁ ^ 2 ∧
    a ^ 2 + c ^ 2 = d₂ ^ 2 ∧
    b ^ 2 + c ^ 2 = d₃ ^ 2

theorem target_bound : HalckeSmallestEulerBrickMaxEdgeBound (240) := by
  exact ⟨le_rfl, 44, 117, 240, 125, 244, 267,
    by decide, by decide, by decide, by norm_num, by decide, by decide, by decide⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

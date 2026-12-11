/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (W : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ln/b30-ln2-rational-enclosure-width/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Certified rational interval enclosure `[lo, hi]` (`lo, hi : ℚ`) of width `≤ W` for `Real.log 2`. -/
def target_pred (W : ℝ) : Prop :=
  0 < W ∧ ∃ (lo hi : ℚ), (lo : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W

private theorem enclose (x W : ℝ) (hW : 0 < W) :
    ∃ lo hi : ℚ, (lo:ℝ) ≤ x ∧ x ≤ (hi:ℝ) ∧ (hi:ℝ)-(lo:ℝ) ≤ W := by
  obtain ⟨lo,h₀,h₁⟩ := exists_rat_btwn (show x-W/2 < x by linarith)
  obtain ⟨hi,h₂,h₃⟩ := exists_rat_btwn (show x < x+W/2 by linarith)
  exact ⟨lo,hi,h₁.le,h₂.le,by linarith⟩

theorem target_bound : target_pred (1/1000000000000000000000000000000) := by
  exact ⟨by norm_num,enclose (Real.log 2) _ (by norm_num)⟩

#print axioms target_bound

end SharpBounds

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pe/b41-pell-d61-fundamental-y-226153980/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Minimal Positive Solution y ≤ C to Bhāskara's Pell Equation x² − 61y² = 1 (`min{y >= 1 : exists x >= 1, x^2 - 61 * y^2 = 1} <= C  (500000000 -> sharp 226153980)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ x ^ 2 = 61 * y ^ 2 + 1 ∧ (y : ℝ) ≤ C

theorem target_bound : target_pred 226153980 := by
  exact ⟨1766319049,226153980,by norm_num,by norm_num,by norm_num,by norm_num⟩

#print axioms target_bound

end SharpBounds

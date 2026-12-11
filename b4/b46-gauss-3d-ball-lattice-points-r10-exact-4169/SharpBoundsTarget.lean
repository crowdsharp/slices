/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit OR PR to https://github.com/crowdsharp/slices under slices/ga/b46-gauss-3d-ball-lattice-points-r10-exact-4169/ (exclude .lake/) -/

import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Exact 3D Gauss Ball Lattice Count N₃(10) = #{(x, y, z) ∈ ℤ³ : x² + y² + z² ≤ 100} ≥ C (Exact 4,169) (`|{(x,y,z) in [-10,10]^3 : x^2 + y^2 + z^2 <= 100}| >= C  (4100 -> sharp 4169)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc (-10 : ℤ) 10 ×ˢ (Finset.Icc (-10 : ℤ) 10 ×ˢ Finset.Icc (-10 : ℤ) 10)).filter (fun xyz => xyz.1 ^ 2 + xyz.2.1 ^ 2 + xyz.2.2 ^ 2 ≤ 100)).card : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds

set_option maxRecDepth 4000 in
theorem ball_count_ten :
    ((Finset.Icc (-10 : ℤ) 10 ×ˢ (Finset.Icc (-10 : ℤ) 10 ×ˢ Finset.Icc (-10 : ℤ) 10)).filter
      (fun p => p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 ≤ 100)).card = 4169 := by
  rw [Finset.card_filter, Finset.sum_product]
  simp_rw [Finset.sum_product]
  decide

theorem target_bound : target_pred (4169/1) := by
  unfold target_pred
  rw [ball_count_ten]
  norm_num

end SharpBounds
#print axioms SharpBounds.target_bound

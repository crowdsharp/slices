/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit OR PR to https://github.com/crowdsharp/slices under slices/ga/b42-gauss-circle-r20-exact-1257/ (exclude .lake/) -/

import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Exact Lattice Point Count N(20) = #{(x, y) ∈ ℤ² : x² + y² ≤ 400} ≥ C (`N(20) = |{(x, y) in [-20..20]^2 : x^2 + y^2 <= 400}| >= C  (1240 -> sharp 1257 vs 400*pi = 1256.64)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((((Finset.Icc (-20 : ℤ) 20) ×ˢ (Finset.Icc (-20 : ℤ) 20)).filter (fun xy => xy.1 ^ 2 + xy.2 ^ 2 ≤ 400)).card : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds

set_option maxRecDepth 4000 in
theorem disk_count_twenty :
    ((Finset.Icc (-20 : ℤ) 20 ×ˢ Finset.Icc (-20 : ℤ) 20).filter
      (fun p => p.1 ^ 2 + p.2 ^ 2 ≤ 400)).card = 1257 := by
  rw [Finset.card_filter, Finset.sum_product]
  decide

theorem target_bound : target_pred (1257/1) := by
  unfold target_pred
  rw [disk_count_twenty]
  norm_num

end SharpBounds
#print axioms SharpBounds.target_bound

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit OR PR to https://github.com/crowdsharp/slices under slices/ga/b35-gauss-circle-r10-exact-317/ (exclude .lake/) -/

import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Exact Lattice Point Count N(100) = #{(x, y) ∈ ℤ² : x² + y² ≤ 100} in a Disk of Radius 10 (`#{(x, y) in Z^2 : x^2 + y^2 <= 100} = C = 317`). -/
def target_pred (C : ℝ) : Prop :=
  (((Finset.Icc (-10 : ℤ) 10 ×ˢ Finset.Icc (-10 : ℤ) 10).filter (fun p => p.1 ^ 2 + p.2 ^ 2 ≤ 100)).card : ℝ) = C

end SharpBounds

namespace SharpBounds

set_option maxRecDepth 4000 in
theorem disk_count_ten :
    ((Finset.Icc (-10 : ℤ) 10 ×ˢ Finset.Icc (-10 : ℤ) 10).filter
      (fun p => p.1 ^ 2 + p.2 ^ 2 ≤ 100)).card = 317 := by decide

theorem target_bound : target_pred (317/1) := by
  unfold target_pred
  rw [disk_count_ten]
  norm_num

end SharpBounds
#print axioms SharpBounds.target_bound

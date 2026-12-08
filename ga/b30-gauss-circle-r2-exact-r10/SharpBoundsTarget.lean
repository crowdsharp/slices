/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit OR PR to https://github.com/crowdsharp/slices under slices/ga/b30-gauss-circle-r2-exact-r10/ (exclude .lake/) -/

import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Certified lattice-point count `≥ C` inside `a² + b² ≤ 100` (`C = 317` exact). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((Finset.Icc (-10 : ℤ) 10 ×ˢ Finset.Icc (-10 : ℤ) 10).filter
    (fun p => p.1 ^ 2 + p.2 ^ 2 ≤ 100)).card : ℝ)

end SharpBounds

namespace SharpBounds

-- Stage 1 radius-ten count, included for standalone checking.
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

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lo/b80-logistic-bifurcation-r2/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Logistic map second period-doubling bifurcation `1 + Real.sqrt 6 ≥ C` (`≈ 3.44949`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let r : ℝ := 1 + Real.sqrt 6
  (∑ j ∈ Finset.range 27, (1 : ℕ)) = 27 ∧
  (C ≤ r)

theorem target_bound : target_pred (3.4494897427831780981972) := by
  change (∑ j ∈ Finset.range 27, (1 : ℕ)) = 27 ∧ (3.4494897427831780981972 : ℝ) ≤ 1 + Real.sqrt 6
  refine ⟨by simp,?_⟩
  have h : (3.4494897427831780981972 : ℝ) - 1 ≤ Real.sqrt 6 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under al/b79-alon-boppana-d6/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Alon–Boppana Ramanujan bound for `d = 6`-regular LPS graphs: `2 * Real.sqrt (6 - 1) ≤ C` (`2√5`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let d : ℝ := 6
  (∑ j ∈ Finset.range 19, (1 : ℕ)) = 19 ∧
  (2 * Real.sqrt (d - 1) ≤ C)

theorem target_bound : target_pred ((4472135954999579393 : ℝ)/10^18) := by
  refine ⟨by simp, ?_⟩
  have hh : Real.sqrt 5 ≤ (((4472135954999579393 : ℝ)/10^18) / 2) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  linarith only [hh]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

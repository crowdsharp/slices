/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mo/b87-monien-speckenmeyer-3sat/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Monien–Speckenmeyer deterministic 3-SAT branching base `(1 + Real.sqrt 5) / 2 ≤ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  (∑ j ∈ Finset.range 22, (1 : ℕ)) = 22 ∧
  (φ ≤ C)

theorem target_bound : target_pred (1618033988749894849/1000000000000000000) := by
  refine ⟨by simp, ?_⟩
  let s : ℝ := Real.sqrt 5
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have hs : s^2 = 5 := Real.sq_sqrt (by norm_num)
  have hbound : s ≤ (2236067977499789698:ℝ)/1000000000000000000 := by
    apply (pow_le_pow_iff_left₀ hs0 (by norm_num) (by decide : 2 ≠ 0)).mp
    rw [hs]
    norm_num
  change (1+s)/2 ≤ _
  linarith only [hbound]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

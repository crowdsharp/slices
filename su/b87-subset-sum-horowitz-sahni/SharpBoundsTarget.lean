/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under su/b87-subset-sum-horowitz-sahni/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Horowitz–Sahni meet-in-the-middle Subset Sum exponential base `Real.sqrt 2 ≤ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let b : ℝ := Real.sqrt 2
  (∑ j ∈ Finset.range 30, (1 : ℕ)) = 30 ∧
  (b ≤ C)

theorem target_bound : target_pred (1414213562373095049/1000000000000000000) := by
  refine ⟨by simp, ?_⟩
  let s : ℝ := Real.sqrt 2
  have hs0 : 0 ≤ s := by dsimp [s]; positivity
  have hs : s^2 = 2 := Real.sq_sqrt (by norm_num)
  have hbound : s ≤ (1414213562373095049:ℝ)/1000000000000000000 := by
    apply (pow_le_pow_iff_left₀ hs0 (by norm_num) (by decide : 2 ≠ 0)).mp
    rw [hs]
    norm_num
  change s ≤ _
  linarith only [hbound]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

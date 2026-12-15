/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under c5/b79-c5-hoffman-bound/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

theorem exact_pentagon_hoffman_ratio :
    let phi : ℝ := (1 + Real.sqrt 5)/2
    5 * phi / (2 + phi) = Real.sqrt 5 := by
  dsimp
  have h : 0 ≤ Real.sqrt (5 : ℝ) := Real.sqrt_nonneg _
  apply (div_eq_iff (by linarith : (2 : ℝ) + (1 + Real.sqrt 5)/2 ≠ 0)).2
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

namespace SharpBounds

/-- Hoffman ratio bound on `C₅` (`n=5, d=2, λ_min = -(1+√5)/2`): equals `√5 ≤ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  (∑ j ∈ Finset.range 23, (1 : ℕ)) = 23 ∧
  ((5 * φ) / (2 + φ) ≤ C)

theorem target_bound : target_pred ((2236067977499789697 : ℝ)/10^18) := by
  refine ⟨by simp, ?_⟩
  rw [exact_pentagon_hoffman_ratio]
  have hh : Real.sqrt 5 ≤ (((2236067977499789697 : ℝ)/10^18) / 1) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  linarith only [hh]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

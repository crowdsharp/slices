/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under be/b71-beta-half-half-pi/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Euler Beta value `Real.Gamma (1/2) ^ 2 / Real.Gamma 1 ≥ C` (exact `π ≈ 3.141592`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let x : ℝ := (1 : ℝ) / 2
  (∑ j ∈ Finset.range 13, (1 : ℕ)) = 13 ∧
  (C ≤ Real.Gamma x ^ 2 / Real.Gamma (2 * x))

theorem target_bound : target_pred 3.14159265358979323846 := by
  refine ⟨by simp, ?_⟩
  change (3.14159265358979323846 : ℝ) ≤ Real.Gamma (1/2)^2 / Real.Gamma (2*(1/2))
  rw [show (2 : ℝ)*(1/2) = 1 by norm_num, Real.Gamma_one_half_eq,
    Real.Gamma_one, div_one, Real.sq_sqrt Real.pi_nonneg]
  exact Real.pi_gt_d20.le

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/po/b83-poincare-1d-unit-interval/ (exclude .lake/) -/


namespace SharpBounds

/-- Sharp 1D Poincaré constant on `[0, 1]`: `1 / Real.pi ^ 2 ≤ C` (`≈ 0.101321`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let p : ℝ := 1 / Real.pi ^ 2
  (∑ j ∈ Finset.range 26, (1 : ℕ)) = 26 ∧
  (p ≤ C)

theorem target_bound : target_pred (0.101321183642337772) := by
  refine ⟨by simp,?_⟩
  apply (div_le_iff₀ (sq_pos_of_pos Real.pi_pos)).2
  have h := (sq_le_sq₀ (by norm_num) Real.pi_pos.le).2 Real.pi_gt_d20.le
  norm_num at h
  linarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

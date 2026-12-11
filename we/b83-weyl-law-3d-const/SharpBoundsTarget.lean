import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/we/b83-weyl-law-3d-const/ (exclude .lake/) -/


namespace SharpBounds

/-- Weyl's 3D eigenvalue counting denominator `6 * Real.pi ^ 2 ≥ C` (`≈ 59.2176`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let w : ℝ := 6 * Real.pi ^ 2
  (∑ j ∈ Finset.range 30, (1 : ℕ)) = 30 ∧
  (C ≤ w)

theorem target_bound : target_pred (59.217626406536151712) := by
  refine ⟨by simp,?_⟩
  have h := (sq_le_sq₀ (by norm_num) Real.pi_pos.le).2 Real.pi_gt_d20.le
  norm_num at h
  linarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

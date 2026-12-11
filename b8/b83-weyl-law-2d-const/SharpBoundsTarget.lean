import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/we/b83-weyl-law-2d-const/ (exclude .lake/) -/


namespace SharpBounds

/-- Weyl's asymptotic eigenvalue law 2D coefficient `4 * Real.pi ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let w : ℝ := 4 * Real.pi
  (∑ j ∈ Finset.range 29, (1 : ℕ)) = 29 ∧
  (C ≤ w)

theorem target_bound : target_pred (12.566370614359172953) := by
  refine ⟨by simp,?_⟩
  linarith only [Real.pi_gt_d20]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

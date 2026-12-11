import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/so/b74-sor-optimal-omega-n3/ (exclude .lake/) -/


namespace SharpBounds

/-- Young's optimal SOR parameter for 3×3 1D Poisson: `2 / (1 + sin (π / 4)) ≤ C` (`4 - 2√2`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let θ : ℝ := Real.pi / 4
  (∑ j ∈ Finset.range 15, (1 : ℕ)) = 15 ∧
  (2 / (1 + Real.sin θ) ≤ C)

theorem target_bound : target_pred (1.171572875253809903) := by
  refine ⟨by simp,?_⟩
  change 2/(1+Real.sin (Real.pi/4)) ≤ _
  rw [Real.sin_pi_div_four]
  apply (div_le_iff₀ (by positivity)).2
  have h : 1.4142135623730950488 ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  linarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ja/b74-jacobi-tridiag-n3-rho/ (exclude .lake/) -/


namespace SharpBounds

/-- Jacobi spectral radius for 3×3 1D Poisson matrix: `cos (π / 4) ≤ C` (`√2 / 2`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let n : ℕ := 3
  (∑ j ∈ Finset.range 13, (1 : ℕ)) = 13 ∧
  (Real.cos (Real.pi / ((n + 1 : ℕ) : ℝ)) ≤ C)

theorem target_bound : target_pred (0.707106781186547525) := by
  refine ⟨by simp,?_⟩
  change Real.cos (Real.pi/4) ≤ _
  rw [Real.cos_pi_div_four]
  have h : Real.sqrt 2 ≤ 1.41421356237309505 := (Real.sqrt_le_iff).2 (by norm_num)
  linarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

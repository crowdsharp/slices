import Mathlib.NumberTheory.LSeries.DirichletContinuation

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ar/b28-artin-holomorphy-quad-factor/ (exclude .lake/) -/


namespace SharpBounds

/-- Locked Mathlib-bound specification for b28-artin-holomorphy-quad-factor. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  0 ≤ C ∧
  (∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
    χ ≠ 1 → Differentiable ℂ (DirichletCharacter.LFunction χ)) ∧
  ∀ (s : ℂ), 2 ≤ s.re →
    ‖DirichletCharacter.LFunction (1 : DirichletCharacter ℂ 1) s - riemannZeta s‖ ≤ C

theorem target_bound : target_pred (0) := by
  refine ⟨le_rfl, ?_, ?_⟩
  · intro q hq χ hχ
    exact DirichletCharacter.differentiable_LFunction hχ
  · intro s _
    simp only [DirichletCharacter.LFunction_modOne_eq, sub_self, norm_zero, le_refl]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

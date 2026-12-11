module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/gr/b58-grover-one-step-amp/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for 1-Step Grover Search on `N = 4` Items:
    `sin(3 * arcsin(1/2))² ≥ C` (exact `C = 1`, deterministic in 1 query!). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let θ : ℝ := Real.arcsin ((1 : ℝ) / 2)
  (∑ j ∈ Finset.range 20, (1 : ℕ)) = 20 ∧
  (C ≤ (Real.sin (3 * θ)) ^ 2)

theorem target_bound : target_pred (1) := by
  dsimp only [target_pred]
  constructor
  · norm_num [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · have hθ : Real.arcsin (1 / 2) = Real.pi / 6 := by
      rw [← Real.sin_pi_div_six]
      exact Real.arcsin_sin (by linarith only [Real.pi_pos]) (by linarith only [Real.pi_pos])
    rw [hθ, show 3 * (Real.pi / 6) = Real.pi / 2 by ring, Real.sin_pi_div_two] <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

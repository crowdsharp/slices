module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mi/b72-minkowski-bound-q-sqrt-m7/ (exclude .lake/) -/


namespace SharpBounds

/-- Minkowski bound for `ℚ(√-7)`: `(2 / π) * √7 ≤ C` (`≈ 1.684342`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let d : ℝ := 7
  (∑ j ∈ Finset.range 20, (1 : ℕ)) = 20 ∧
  ((2 / Real.pi) * Real.sqrt d ≤ C)

theorem target_bound : target_pred (842171 / 500000) := by
  dsimp only [target_pred]
  constructor
  · norm_num [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  · have hs : Real.sqrt 7 ≤ ((842171/500000:ℝ)*3.14159265358979323846)/2 := by
      rw [Real.sqrt_le_iff]
      constructor <;> norm_num
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ Real.pi_pos).mpr
    have h := mul_le_mul_of_nonneg_left Real.pi_gt_d20.le (by positivity : 0 ≤ (842171/500000:ℝ))
    linarith only [hs,h]

end SharpBounds

#print axioms SharpBounds.target_bound

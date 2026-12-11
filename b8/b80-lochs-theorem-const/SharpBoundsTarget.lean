module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lo/b80-lochs-theorem-const/ (exclude .lake/) -/


namespace SharpBounds

/-- Lochs's theorem constant `(6 * Real.log 2 * Real.log 10) / Real.pi ^ 2 ≥ C` (`≈ 0.97027`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let L : ℝ := (6 * Real.log 2 * Real.log 10) / Real.pi ^ 2
  (∑ j ∈ Finset.range 24, (1 : ℕ)) = 24 ∧
  (C ≤ L)

theorem target_bound : target_pred (97027 / 100000) := by
  dsimp only [target_pred]
  constructor
  · norm_num [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · apply (le_div_iff₀ (pow_pos Real.pi_pos 2)).mpr
    have hpi := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le 2
    have h10 : (0.6931471803 + 1.6094379123 : ℝ) ≤ Real.log 10 := by
      rw [Real.log_ten_eq]
      linarith only [Real.log_two_gt_d9, Real.log_five_gt_d9]
    have hprod := mul_le_mul Real.log_two_gt_d9.le h10
      (by norm_num : 0 ≤ (0.6931471803 + 1.6094379123 : ℝ)) (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
    nlinarith only [hpi, hprod]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

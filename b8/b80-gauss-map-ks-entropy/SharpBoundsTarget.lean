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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ga/b80-gauss-map-ks-entropy/ (exclude .lake/) -/


namespace SharpBounds

/-- Rohlin KS entropy of the Gauss continued-fraction map `Real.pi ^ 2 / (6 * Real.log 2) ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let h : ℝ := Real.pi ^ 2 / (6 * Real.log 2)
  (∑ j ∈ Finset.range 23, (1 : ℕ)) = 23 ∧
  (C ≤ h)

theorem target_bound : target_pred (237313 / 100000) := by
  dsimp only [target_pred]
  constructor
  · norm_num [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 6) (Real.log_pos (by norm_num)))).mpr
    have hp := pow_le_pow_left₀ (by norm_num : 0 ≤ (3.14159265358979323846 : ℝ)) Real.pi_gt_d20.le 2
    linarith only [hp, Real.log_two_lt_d9]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

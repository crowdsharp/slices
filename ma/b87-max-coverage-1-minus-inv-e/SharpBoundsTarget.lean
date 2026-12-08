module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ma/b87-max-coverage-1-minus-inv-e/ (exclude .lake/) -/


namespace SharpBounds

/-- Feige's optimal Max-k-Coverage approximation threshold `1 - Real.exp (-1) ≥ C` (`≈ 0.63212`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let r : ℝ := 1 - Real.exp (-1)
  (∑ j ∈ Finset.range 16, (1 : ℕ)) = 16 ∧
  (C ≤ r)

theorem target_bound : target_pred (15803 / 25000) := by
  dsimp only [target_pred]
  constructor
  · norm_num [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · rw [Real.exp_neg]
    have h : (Real.exp 1)⁻¹ ≤ 1 - (15803/25000 : ℝ) := by
      rw [← one_div]
      apply (div_le_iff₀ (Real.exp_pos _)).mpr
      linarith only [Real.exp_one_gt_d9]
    linarith only [h]

end SharpBounds

#print axioms SharpBounds.target_bound

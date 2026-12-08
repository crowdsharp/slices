module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ts/b84-tsirelson-chsh-bound/ (exclude .lake/) -/


namespace SharpBounds

/-- Tsirelson quantum CHSH bound `2 * Real.sqrt 2 ≤ C` (`≈ 2.828427`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let s : ℝ := 2 * Real.sqrt 2
  (∑ j ∈ Finset.range 6, (1 : ℕ)) = 6 ∧
  (s ≤ C)

theorem target_bound : target_pred (282843 / 100000) := by
  dsimp only [target_pred]
  constructor
  · norm_num [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · have hs : Real.sqrt 2 ≤ (282843 / 200000 : ℝ) := by
      rw [Real.sqrt_le_iff]
      constructor <;> norm_num
    linarith only [hs]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

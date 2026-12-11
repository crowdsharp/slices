module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mi/b72-minkowski-bound-q-sqrt-5/ (exclude .lake/) -/


namespace SharpBounds

/-- Minkowski bound for `ℚ(√5)`: `√5 / 2 ≤ C` (`≈ 1.118034`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let d : ℝ := 5
  (∑ j ∈ Finset.range 21, (1 : ℕ)) = 21 ∧
  (Real.sqrt d / 2 ≤ C)

theorem target_bound : target_pred (559017 / 500000) := by
  dsimp only [target_pred]
  constructor
  · norm_num [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  · rw [div_le_iff₀ (by norm_num : (0:ℝ)<2), Real.sqrt_le_iff]
    constructor <;> norm_num

end SharpBounds

#print axioms SharpBounds.target_bound

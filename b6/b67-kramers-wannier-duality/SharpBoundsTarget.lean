module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/kr/b67-kramers-wannier-duality/ (exclude .lake/) -/


namespace SharpBounds

/-- Kramers–Wannier self-duality identity: `|Real.sinh (Real.log (1 + Real.sqrt 2)) - 1| ≤ C` (`C = 0`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let x : ℝ := Real.log (1 + Real.sqrt 2)
  (∑ j ∈ Finset.range 30, (1 : ℕ)) = 30 ∧
  (|Real.sinh x - 1| ≤ C)

theorem target_bound : target_pred (0) := by
  dsimp only [target_pred]
  constructor
  · norm_num [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  · have hp : 0 < 1+Real.sqrt 2 := by positivity
    rw [Real.sinh_eq,Real.exp_neg,Real.exp_log hp]
    have hs : Real.sqrt 2 ^ 2 = (2:ℝ) := Real.sq_sqrt (by norm_num)
    have h : (1+Real.sqrt 2 - (1+Real.sqrt 2)⁻¹)/2 = 1 := by
      field_simp [hp.ne']
      nlinarith only [hs]
    norm_num [h]

end SharpBounds

#print axioms SharpBounds.target_bound

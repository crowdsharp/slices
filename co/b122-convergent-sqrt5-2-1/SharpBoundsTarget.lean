module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.GroupWithZero.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/co/b122-convergent-sqrt5-2-1/ (exclude .lake/) -/


namespace SharpBounds

/-- Convergent Quality for √5 at 2/1: 1/(q²|p/q - √5|) ≥ C (≈ 4.236) (Diophantine approximation quality of convergent 2/1 to √5). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C * (((1 : ℝ) ^ 2) * |(2 : ℝ) / (1 : ℝ) - Real.sqrt (5 : ℝ)|) ≤ 1

theorem target_bound : target_pred (423 / 100) := by
  unfold target_pred
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hlo : (17469281074217107 / 7812500000000000 : ℝ) ≤ Real.sqrt 5 := by
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [hsq] <;> norm_num
  have hhi : Real.sqrt 5 ≤ (2236067977499789697 / 1000000000000000000 : ℝ) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [hsq] <;> norm_num
  have hb : |(2 : ℝ) / 1 - Real.sqrt 5| ≤ (236067977499789697 / 1000000000000000000 : ℝ) :=
    abs_le.mpr ⟨by linarith only [hhi], by linarith only [hlo]⟩
  linarith only [hb]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

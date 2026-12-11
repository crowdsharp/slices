module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/co/b122-convergent-sqrt10-19-6/ (exclude .lake/) -/


namespace SharpBounds

/-- Convergent Quality for √10 at 19/6: 1/(q²|p/q - √10|) ≥ C (≈ 6.329) (Diophantine approximation quality of convergent 19/6 to √10). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C * (((6 : ℝ) ^ 2) * |(19 : ℝ) / (6 : ℝ) - Real.sqrt (10 : ℝ)|) ≤ 1

theorem target_bound : target_pred (158 / 25) := by
  unfold target_pred
  have hsq : Real.sqrt 10 ^ 2 = 10 := Real.sq_sqrt (by norm_num)
  have hlo : (3162277660168379331 / 1000000000000000000 : ℝ) ≤ Real.sqrt 10 := by
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [hsq] <;> norm_num
  have hhi : Real.sqrt 10 ≤ (790569415042094833 / 250000000000000000 : ℝ) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [hsq] <;> norm_num
  have hb : |(19 : ℝ) / 6 - Real.sqrt 10| ≤ (13167019494862007 / 3000000000000000000 : ℝ) :=
    abs_le.mpr ⟨by linarith only [hhi], by linarith only [hlo]⟩
  linarith only [hb]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/co/b122-convergent-sqrt6-49-20/ (exclude .lake/) -/


namespace SharpBounds

/-- Convergent Quality for √6 at 49/20: 1/(q²|p/q - √6|) ≥ C (≈ 4.899) (Diophantine approximation quality of convergent 49/20 to √6). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C * (((20 : ℝ) ^ 2) * |(49 : ℝ) / (20 : ℝ) - Real.sqrt (6 : ℝ)|) ≤ 1

theorem target_bound : target_pred (489 / 100) := by
  unfold target_pred
  have hsq : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hlo : (1224744871391589049 / 500000000000000000 : ℝ) ≤ Real.sqrt 6 := by
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [hsq] <;> norm_num
  have hhi : Real.sqrt 6 ≤ (2449489742783178099 / 1000000000000000000 : ℝ) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [hsq] <;> norm_num
  have hb : |(49 : ℝ) / 20 - Real.sqrt 6| ≤ (255128608410951 / 500000000000000000 : ℝ) :=
    abs_le.mpr ⟨by linarith only [hhi], by linarith only [hlo]⟩
  linarith only [hb]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/co/b122-convergent-sqrt14-15-4/ (exclude .lake/) -/


namespace SharpBounds

/-- Convergent Quality for √14 at 15/4: 1/(q²|p/q - √14|) ≥ C (≈ 7.492) (Diophantine approximation quality of convergent 15/4 to √14). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C * (((4 : ℝ) ^ 2) * |(15 : ℝ) / (4 : ℝ) - Real.sqrt (14 : ℝ)|) ≤ 1

theorem target_bound : target_pred (749 / 100) := by
  unfold target_pred
  have hsq : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num)
  have hlo : (748331477354788277 / 200000000000000000 : ℝ) ≤ Real.sqrt 14 := by
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [hsq] <;> norm_num
  have hhi : Real.sqrt 14 ≤ (1870828693386970693 / 500000000000000000 : ℝ) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [hsq] <;> norm_num
  have hb : |(15 : ℝ) / 4 - Real.sqrt 14| ≤ (1668522645211723 / 200000000000000000 : ℝ) :=
    abs_le.mpr ⟨by linarith only [hhi], by linarith only [hlo]⟩
  linarith only [hb]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

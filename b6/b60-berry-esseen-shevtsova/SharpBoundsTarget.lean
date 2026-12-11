module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/be/b60-berry-esseen-shevtsova/ (exclude .lake/) -/


namespace SharpBounds

/-- Berry–Esseen universal constant lower-envelope benchmark: `C ≥ (√10 + 3) / (6 √(2π))` (Esseen's exact lower bound ≈ 0.40973). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  0 < C ∧
  (Real.sqrt 10 + 3) / (6 * Real.sqrt (2 * Real.pi)) ≤ C ∧
  ∀ (p : ℝ), p ∈ Set.Ioo (0 : ℝ) 1 →
    (p ^ 2 + (1 - p) ^ 2) / Real.sqrt (p * (1 - p)) ≥ 0

theorem target_bound : target_pred (1187 / 2500) := by
  unfold target_pred
  refine ⟨by norm_num, ?_, ?_⟩
  · have hp : (0 : ℝ) ≤ 2 * Real.pi := by positivity
    have hs : (5/2 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
      apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt hp]
      linarith [Real.pi_gt_d4]
    have ht : Real.sqrt 10 ≤ (4 : ℝ) := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
      rw [Real.sq_sqrt (by norm_num)] <;> norm_num
    apply (div_le_iff₀ (show 0 < 6 * Real.sqrt (2 * Real.pi) by positivity)).mpr
    linarith only [hs,ht]
  · intro p hp
    exact div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Real.sqrt_nonneg _)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pr/b35-pretentious-unit-circle-triangle-ineq/ (exclude .lake/) -/


namespace SharpBounds

/-- Granville–Soundararajan Unit-Disk Pretentious Triangle Constant: √(1 − Re(z w̄)) ≤ C · (√(1 − Re z) + √(1 − Re w)) (`For all u, v in R, sqrt(1 - cos(u - v)) <= C * (sqrt(1 - cos u) + sqrt(1 - cos v))  (exact C = 1)`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ (∀ a b : ℝ, Real.sqrt (1 - Real.cos (a - b)) ≤ C * (Real.sqrt (1 - Real.cos a) + Real.sqrt (1 - Real.cos b))) ∧ ∃ a : ℝ, Real.cos a ≠ 1 ∧ C * Real.sqrt (1 - Real.cos a) ≤ Real.sqrt (1 - Real.cos (a - 0))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (1) := by
  unfold target_pred
  refine ⟨by norm_num, ?_, ?_⟩
  · intro a b
    have he (t : ℝ) : Real.sqrt (1 - Real.cos t) = Real.sqrt 2 * |Real.sin (t/2)| := by
      have hc := Real.cos_two_mul_eq_one_sub (x:=t/2)
      rw [show 2*(t/2) = t by ring] at hc
      rw [hc, show (1:ℝ) - (1 - 2 * Real.sin (t / 2)^2) = 2*Real.sin (t/2)^2 by ring,
        Real.sqrt_mul (by norm_num), Real.sqrt_sq_eq_abs]
    simp only [one_mul, he]
    rw [show (a-b)/2 = a/2-b/2 by ring, Real.sin_sub, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    calc
      _ ≤ |Real.sin (a/2) * Real.cos (b/2)| + |Real.cos (a/2) * Real.sin (b/2)| := abs_sub _ _
      _ ≤ _ := by
        simp only [abs_mul]
        exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
          (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))
  · exact ⟨Real.pi, by norm_num [Real.cos_pi], by norm_num⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

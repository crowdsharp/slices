import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/be/b74-bernstein-trig-deg1/ (exclude .lake/) -/


namespace SharpBounds

/-- Degree-1 Bernstein trigonometric inequality: `|-a*sin θ + b*cos θ| ≤ C * √(a^2 + b^2)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b θ : ℝ, |-a * Real.sin θ + b * Real.cos θ| ≤ C * Real.sqrt (a ^ 2 + b ^ 2)

theorem target_bound : target_pred (1) := by
  intro a b θ
  rw [one_mul]
  apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (Real.sqrt_nonneg _)
  rw [sq_abs,Real.sq_sqrt (by positivity)]
  have he : (-a*Real.sin θ+b*Real.cos θ)^2+(a*Real.cos θ+b*Real.sin θ)^2 = a^2+b^2 := by
    calc
      _ = (a^2+b^2)*(Real.sin θ ^ 2+Real.cos θ ^ 2) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq,mul_one]
  nlinarith only [he,sq_nonneg (a*Real.cos θ+b*Real.sin θ)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

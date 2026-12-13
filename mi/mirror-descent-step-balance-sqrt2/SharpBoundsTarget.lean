/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.MirrorDescentStepBalanceSqrt2Bound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : MirrorDescentStepBalanceSqrt2Bound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mi/mirror-descent-step-balance-sqrt2/ (exclude .lake/) -/

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharpSteps

theorem square_defect {A B η : ℝ} (hA : 0 < A) (hB : 0 < B) (hη : 0 < η) :
    (Real.sqrt 2 * A - η * Real.sqrt (A*B))^2 =
      (2*η*A) * (A/η + (η/2)*B - Real.sqrt 2 * Real.sqrt (A*B)) := by
  have hR : Real.sqrt (2:ℝ)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hS : Real.sqrt (A*B)^2 = A*B := Real.sq_sqrt (mul_nonneg hA.le hB.le)
  calc
    _ = Real.sqrt 2 ^ 2 * A^2 + η^2 * Real.sqrt (A*B)^2 -
          2 * Real.sqrt 2 * A * η * Real.sqrt (A*B) := by ring
    _ = _ := by rw [hR,hS]; field_simp

theorem no_smaller_balance {A B η : ℝ} (hA : 0 < A) (hB : 0 < B) (hη : 0 < η) :
    Real.sqrt 2 * Real.sqrt (A*B) ≤ A/η + (η/2)*B := by
  have h := sq_nonneg (Real.sqrt 2 * A - η * Real.sqrt (A*B))
  rw [square_defect hA hB hη] at h
  exact sub_nonneg.1 ((mul_nonneg_iff_of_pos_left (by positivity)).1 h)

theorem balance_attained {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ∃ η : ℝ, 0 < η ∧ A/η + (η/2)*B = Real.sqrt 2 * Real.sqrt (A*B) := by
  let η := Real.sqrt 2 * A / Real.sqrt (A*B)
  have hη : 0 < η := by dsimp [η]; positivity
  refine ⟨η,hη,?_⟩
  have h := square_defect hA hB hη
  have hz : Real.sqrt 2 * A - η * Real.sqrt (A*B) = 0 := by
    dsimp [η]
    rw [div_mul_cancel₀ _ (by positivity), sub_self]
  rw [hz, zero_pow (by decide)] at h
  rcases (mul_eq_zero.mp h.symm) with hh | hh
  · exact ((by positivity : 0 < 2*η*A).ne' hh).elim
  · exact sub_eq_zero.mp hh

end CrowdSharpSteps

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Optimal Step-Size Balance Constant inf_{η > 0} (A / η + (η / 2) B) / √(A B) (C = √2 ≈ 1.41421) (`mirror-descent-step-balance-sqrt2`):
    Optimal step-size tuning constant inf_{eta > 0} (A/eta + eta*B/2) / sqrt(A*B) = sqrt(2). -/
def MirrorDescentStepBalanceSqrt2Bound (C : ℝ) : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B →
    ∃ η : ℝ, 0 < η ∧ (A / η) + (η / 2) * B ≤ C * Real.sqrt (A * B)

theorem target_bound : MirrorDescentStepBalanceSqrt2Bound ((14142135623730950489 : ℝ)/10^19) := by
  intro A B hA hB
  obtain ⟨eta, he, h⟩ := CrowdSharpSteps.balance_attained hA hB
  have hu : Real.sqrt 2 ≤ (14142135623730950489 : ℝ)/10^19 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  exact ⟨eta, he, h.le.trans (mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg _))⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

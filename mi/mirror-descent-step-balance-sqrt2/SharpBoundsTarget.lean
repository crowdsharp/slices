import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.MirrorDescentStepBalanceSqrt2Bound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : MirrorDescentStepBalanceSqrt2Bound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mi/mirror-descent-step-balance-sqrt2/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Optimal Step-Size Balance Constant inf_{η > 0} (A / η + (η / 2) B) / √(A B) (C = √2 ≈ 1.41421) (`mirror-descent-step-balance-sqrt2`):
    Optimal step-size tuning constant inf_{eta > 0} (A/eta + eta*B/2) / sqrt(A*B) = sqrt(2). -/
def MirrorDescentStepBalanceSqrt2Bound (C : ℝ) : Prop :=
  ∀ A B : ℝ, 0 < A → 0 < B →
    ∃ η : ℝ, 0 < η ∧ (A / η) + (η / 2) * B ≤ C * Real.sqrt (A * B)

theorem target_bound : MirrorDescentStepBalanceSqrt2Bound (1414213563/1000000000) := by
  intro A B hA hB
  let q := Real.sqrt (2 * (A * B))
  have hq : 0 < q := Real.sqrt_pos.mpr (by positivity)
  have hs : q^2 = 2 * (A * B) := Real.sq_sqrt (by positivity)
  let η := q / B
  have hη : 0 < η := div_pos hq hB
  have hηB : η * B = q := div_mul_cancel₀ _ hB.ne'
  have hAη : A / η = q / 2 := by
    apply (div_eq_iff hη.ne').mpr
    calc
      A = q^2 / (2 * B) := by rw [hs]; field_simp
      _ = q / 2 * η := by simp only [η]; ring
  have hroot : Real.sqrt 2 ≤ (1414213563 / 1000000000 : ℝ) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨η, hη, ?_⟩
  have hqb : η / 2 * B = q / 2 := by rw [div_mul_eq_mul_div, hηB]
  rw [hAη, hqb, add_halves]
  dsimp only [q]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg _)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

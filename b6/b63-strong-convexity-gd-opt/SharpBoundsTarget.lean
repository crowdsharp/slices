/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/st/b63-strong-convexity-gd-opt/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Optimal step `η = 2/(L + μ)` contraction bound: `|1 - 2*λ/(L + μ)| ≤ C * (L - μ)/(L + μ)` for `λ ∈ [μ, L]` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ L μ lam : ℝ, 0 < μ → μ ≤ lam → lam ≤ L →
    |1 - 2 * lam / (L + μ)| ≤ C * ((L - μ) / (L + μ))

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro L μ lam hμ hμlam hlamL
  have hd : 0 < L + μ := by linarith
  have heq : 1 - 2 * lam / (L + μ) = (L + μ - 2 * lam) / (L + μ) := by
    field_simp [hd.ne']
  rw [one_mul, heq, abs_div, abs_of_pos hd]
  apply div_le_div_of_nonneg_right _ hd.le
  rw [abs_le]
  constructor <;> linarith

#print axioms target_bound

end SharpBounds

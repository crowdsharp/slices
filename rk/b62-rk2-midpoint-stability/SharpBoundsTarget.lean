module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/rk/b62-rk2-midpoint-stability/ (exclude .lake/) -/


namespace SharpBounds

/-- RK2 real stability interval `[-C, 0]`: `∀ z ∈ [-C, 0], |1 + z + z^2 / 2| ≤ 1` (`C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ z : ℝ, -C ≤ z → z ≤ 0 → |1 + z + z ^ 2 / 2| ≤ 1

theorem target_bound : target_pred (2) := by
  unfold target_pred
  refine ⟨by norm_num, ?_⟩
  intro z hz₁ hz₂
  have h := mul_nonneg (neg_nonneg.mpr hz₂) (show 0 ≤ z + 2 by linarith only [hz₁])
  exact abs_le.mpr ⟨by nlinarith only [sq_nonneg (z + 1)], by nlinarith only [h]⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

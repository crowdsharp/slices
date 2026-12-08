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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ko/b71-koebe-distortion-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Koebe upper vs. lower growth comparison on `[0, 1)`: `C * (r / (1 + r)^2) ≤ r / (1 - r)^2` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ r : ℝ, 0 ≤ r → r < 1 → C * (r / (1 + r) ^ 2) ≤ r / (1 - r) ^ 2

theorem target_bound : target_pred (1) := by
  intro r hr hr1
  rw [one_mul]
  apply div_le_div_of_nonneg_left hr (pow_pos (sub_pos.mpr hr1) 2)
  exact pow_le_pow_left₀ (by linarith) (by linarith) 2

end SharpBounds

#print axioms SharpBounds.target_bound

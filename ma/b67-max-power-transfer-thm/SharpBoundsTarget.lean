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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ma/b67-max-power-transfer-thm/ (exclude .lake/) -/


namespace SharpBounds

/-- Jacobi's maximum power transfer theorem: `RL / (RS + RL)^2 ≤ C / RS` for `RS > 0, RL ≥ 0` (`C = 1/4`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ RS RL : ℝ, 0 < RS → 0 ≤ RL → RL / (RS + RL) ^ 2 ≤ C / RS

theorem target_bound : target_pred (1 / 4) := by
  refine ⟨by norm_num,?_⟩
  intro r s hr hs
  apply (div_le_div_iff₀ (pow_pos (add_pos_of_pos_of_nonneg hr hs) 2) hr).mpr
  nlinarith only [sq_nonneg (r-s)]

end SharpBounds

#print axioms SharpBounds.target_bound

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sk/b63-ski-rental-det-ratio/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Deterministic ski-rental competitive ratio: `∀ B ≥ 1, (2*B - 1) / B ≤ C` (`C = 2`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ B : ℕ, 1 ≤ B → (2 * (B : ℝ) - 1) / (B : ℝ) ≤ C

theorem target_bound : target_pred (2) := by
  refine ⟨by norm_num, ?_⟩
  intro B hB
  have hp : 0 < (B : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hB)
  exact (div_le_iff₀ hp).2 (by linarith)

#print axioms target_bound

end SharpBounds

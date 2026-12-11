import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under pl/b67-planck-rayleigh-jeans-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Planck vs. Rayleigh–Jeans upper bound `1 / (Real.exp x - 1) ≤ C / x` for all `x > 0` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ x : ℝ, 0 < x → 1 / (Real.exp x - 1) ≤ C / x

theorem target_bound : target_pred (1) := by
  refine ⟨zero_lt_one, ?_⟩
  intro x hx
  have h := Real.add_one_le_exp x
  have hh : x ≤ Real.exp x - 1 := by linarith only [h]
  exact one_div_le_one_div_of_le hx hh

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

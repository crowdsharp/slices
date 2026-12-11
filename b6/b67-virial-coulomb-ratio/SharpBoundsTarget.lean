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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/vi/b67-virial-coulomb-ratio/ (exclude .lake/) -/


namespace SharpBounds

/-- Virial theorem ratio for 1/r potentials: `2*T + V = 0 ∧ T > 0 → C * (-(T + V)) ≤ T` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ T V : ℝ, 0 < T → 2 * T + V = 0 → C * (-(T + V)) ≤ T

theorem target_bound : target_pred (1) := by
  intro t v _ h
  linarith only [h]

end SharpBounds

#print axioms SharpBounds.target_bound

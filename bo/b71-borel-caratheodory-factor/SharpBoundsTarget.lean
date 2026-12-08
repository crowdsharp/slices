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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bo/b71-borel-caratheodory-factor/ (exclude .lake/) -/


namespace SharpBounds

/-- Borel–Carathéodory Harnack factor lower bound `(R + r) / (R - r) ≥ C` for `0 ≤ r < R` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ r R : ℝ, 0 ≤ r → r < R → C ≤ (R + r) / (R - r)

theorem target_bound : target_pred (1) := by
  intro r R hr hR
  exact (le_div_iff₀ (sub_pos.mpr hR)).mpr (by linarith)

end SharpBounds

#print axioms SharpBounds.target_bound

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/id/b67-ideal-gas-isothermal-work/ (exclude .lake/) -/


namespace SharpBounds

/-- Isothermal ideal-gas expansion work nonnegativity `C ≤ Real.log (V2 / V1)` for `0 < V1 ≤ V2` (`C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ V1 V2 : ℝ, 0 < V1 → V1 ≤ V2 → C ≤ Real.log (V2 / V1)

theorem target_bound : target_pred (0) := by
  intro a b ha hab
  exact Real.log_nonneg ((le_div_iff₀ ha).mpr (by simpa only [one_mul] using hab))

end SharpBounds

#print axioms SharpBounds.target_bound

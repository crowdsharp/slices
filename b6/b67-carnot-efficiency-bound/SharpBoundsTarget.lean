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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ca/b67-carnot-efficiency-bound/ (exclude .lake/) -/


namespace SharpBounds

/-- Carnot efficiency upper bound `1 - TC / TH ≤ C` for all `0 < TC ≤ TH` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ TC TH : ℝ, 0 < TC → TC ≤ TH → 1 - TC / TH ≤ C

theorem target_bound : target_pred (1) := by
  intro a b ha hab
  have h := div_nonneg ha.le (ha.le.trans hab)
  linarith only [h]

end SharpBounds

#print axioms SharpBounds.target_bound

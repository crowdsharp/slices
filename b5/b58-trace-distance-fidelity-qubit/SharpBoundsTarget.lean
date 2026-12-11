module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/tr/b58-trace-distance-fidelity-qubit/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Fuchs–van de Graaf Relation on Pure Qubit States:
    for `F = |⟨u, v⟩| ∈ [0, 1]` and `D = √(1 - F²)`, `1 - F ≤ C · D` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ F : ℝ, 0 ≤ F → F ≤ 1 → 1 - F ≤ C * Real.sqrt (1 - F ^ 2)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro F hF hF'
  rw [one_mul]
  apply Real.le_sqrt_of_sq_le
  nlinarith only [mul_nonneg hF (sub_nonneg.mpr hF')]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

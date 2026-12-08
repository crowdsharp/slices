module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/en/b67-energy-momentum-invariant/ (exclude .lake/) -/


namespace SharpBounds

/-- Relativistic energy-momentum lower bound `√(m^2 * c^4 + p^2 * c^2) ≥ C * |p| * c` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ m p c : ℝ, 0 ≤ m → 0 < c → C * |p| * c ≤ Real.sqrt (m ^ 2 * c ^ 4 + p ^ 2 * c ^ 2)

theorem target_bound : target_pred (1) := by
  intro m p c _ hc
  rw [one_mul]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, sq_abs]
  nlinarith only [mul_nonneg (sq_nonneg m) (pow_nonneg hc.le 4)]

end SharpBounds

#print axioms SharpBounds.target_bound

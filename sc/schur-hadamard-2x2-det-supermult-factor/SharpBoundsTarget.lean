/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under sc/schur-hadamard-2x2-det-supermult-factor/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Sharp Oppenheim–Schur 2×2 Hadamard Determinant Ratio det(A ∘ B) / (det(A) det(B)) ≥ 1 (`schur-hadamard-2x2-det-supermult-factor`):
    Sharp multiplicative lower bound constant 1 in det(A ∘ B) ≥ C det(A) det(B) for 2×2 PSD matrices. -/
def target_prop (C : ℝ) : Prop :=
  C ≤ 1 ∧
  ∀ (a00 a11 a01 b00 b11 b01 : ℝ),
    0 ≤ a00 → 0 ≤ a11 → a01 ^ 2 ≤ a00 * a11 →
    0 ≤ b00 → 0 ≤ b11 → b01 ^ 2 ≤ b00 * b11 →
    C * ((a00 * a11 - a01 ^ 2) * (b00 * b11 - b01 ^ 2)) ≤ (a00 * b00) * (a11 * b11) - (a01 * b01) ^ 2

private theorem determinant_bound (a b c d e f : ℝ)
    (ha : c^2 ≤ a*b) (hb : f^2 ≤ d*e) :
    (a*b-c^2)*(d*e-f^2) ≤ (a*d)*(b*e)-(c*f)^2 := by
  have hA := mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hb)
  have hB := mul_nonneg (sq_nonneg f) (sub_nonneg.mpr ha)
  nlinarith only [hA,hB]

theorem target_bound : target_prop 1 := by
  refine ⟨le_rfl, fun a b c d e f _ _ ha _ _ hb => ?_⟩
  simpa only [one_mul] using determinant_bound a b c d e f ha hb

end SharpBounds

#print axioms SharpBounds.target_bound

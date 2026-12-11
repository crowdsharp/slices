/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_2x2_psd_hadamard_determinant_superadditivity_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_2x2_psd_hadamard_determinant_superadditivity_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-2x2-psd-hadamard-determinant-superadditivity`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-2x2-psd-hadamard-determinant-superadditivity/ (exclude .lake/) -/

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

namespace CrowdSharp.Lemmas

/-- Oppenheim 2×2 Hadamard Determinant Super-Multiplicativity (det(A ∘ B) ≥ det(A) det(B) + A₀₁² (B₀₀B₁₁−B₀₁²) + … ≥ det(A) det(B)) (`lemma-2x2-psd-hadamard-determinant-superadditivity`): Proves Oppenheim's inequality det(A ∘ B) ≥ det(A) · det(B) on all 2×2 symmetric positive-semidefinite matrices A, B. -/
def lemma_2x2_psd_hadamard_determinant_superadditivity_spec : Prop :=
  ∀ (a00 a11 a01 b00 b11 b01 : ℝ),
    0 ≤ a00 → 0 ≤ a11 → a01 ^ 2 ≤ a00 * a11 →
    0 ≤ b00 → 0 ≤ b11 → b01 ^ 2 ≤ b00 * b11 →
    (a00 * a11 - a01 ^ 2) * (b00 * b11 - b01 ^ 2) ≤ (a00 * b00) * (a11 * b11) - (a01 * b01) ^ 2

private theorem determinant_bound (a b c d e f : ℝ)
    (ha : c^2 ≤ a*b) (hb : f^2 ≤ d*e) :
    (a*b-c^2)*(d*e-f^2) ≤ (a*d)*(b*e)-(c*f)^2 := by
  have hA := mul_nonneg (sq_nonneg c) (sub_nonneg.mpr hb)
  have hB := mul_nonneg (sq_nonneg f) (sub_nonneg.mpr ha)
  nlinarith only [hA,hB]

theorem target_lemma : lemma_2x2_psd_hadamard_determinant_superadditivity_spec := by
  intro a b c d e f _ _ ha _ _ hb
  exact determinant_bound a b c d e f ha hb

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

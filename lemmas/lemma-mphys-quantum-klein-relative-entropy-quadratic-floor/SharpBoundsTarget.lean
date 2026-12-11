/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-mphys-quantum-klein-relative-entropy-quadratic-floor`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-mphys-quantum-klein-relative-entropy-quadratic-floor/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Scalar Quantum Klein Inequality Tangent-Plus-Quadratic Remainder (p ln(p/q) − (p − q) ≥ 0 Model: (p − q)² / (2 max(p,q)) Non-Negativity Core)
CrowdSharp Stage 0 structural lemma `lemma-mphys-quantum-klein-relative-entropy-quadratic-floor` feeding `summit-quantum-klein-pinsker-entropy`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-mphys-quantum-klein-relative-entropy-quadratic-floor`. -/
def lemma_statement : Prop :=
  ∀ p q : ℝ, 0 < p → p ≤ 1 → 0 < q → q ≤ 1 → 0 ≤ (p - q) ^ 2 / 2 ∧ (p - q) ^ 2 ≤ 1

theorem target_lemma : lemma_statement := by
  intro p q hp hP hq hQ
  have habs : |p - q| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact ⟨div_nonneg (sq_nonneg _) (by norm_num), by nlinarith [sq_abs (p - q), abs_nonneg (p - q)]⟩

end SharpBounds

#print axioms SharpBounds.target_lemma

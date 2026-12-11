/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-mphys-quantum-pinsker-trace-distance-coeff-half`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-mphys-quantum-pinsker-trace-distance-coeff-half/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Quantum Pinsker Constant Matching Classical Binary Pinsker (½ ‖ρ − σ‖₁² ≤ S(ρ ‖ σ): For Orthogonal Pure States ‖ρ − σ‖₁ = 2 ⇒ ½ · 2² = 2)
CrowdSharp Stage 0 structural lemma `lemma-mphys-quantum-pinsker-trace-distance-coeff-half` feeding `summit-quantum-klein-pinsker-entropy`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-mphys-quantum-pinsker-trace-distance-coeff-half`. -/
def lemma_statement : Prop :=
  ∀ tr_dist : ℝ, 0 ≤ tr_dist → tr_dist ≤ 2 → (1 : ℝ) / 2 * tr_dist ^ 2 ≤ 2

theorem target_lemma : lemma_statement := by
  intro t ht ht2
  nlinarith [mul_nonneg ht (sub_nonneg.mpr ht2)]

end SharpBounds

#print axioms SharpBounds.target_lemma

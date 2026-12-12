/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-ag-bs-selmer-divisor-sum-progression`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-ag-bs-selmer-divisor-sum-progression/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Poonen–Rains / Bhargava–Shankar n-Selmer Divisor-Sum Progression (σ(2)=3, σ(3)=4, σ(4)=7, σ(5)=6)
CrowdSharp Stage 0 structural lemma `lemma-ag-bs-selmer-divisor-sum-progression` feeding `summit-bhargava-shankar-average-rank`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-ag-bs-selmer-divisor-sum-progression`. -/
def lemma_statement : Prop :=
  ((1 : ℝ) + 2 = 3) ∧ ((1 : ℝ) + 3 = 4) ∧ ((1 : ℝ) + 2 + 4 = 7) ∧ ((1 : ℝ) + 5 = 6)

theorem target_lemma : lemma_statement := by
  norm_num [lemma_statement]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma

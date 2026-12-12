/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-ag-bs-2selmer-implies-avg-rank-le-3-2`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-ag-bs-2selmer-implies-avg-rank-le-3-2/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Bhargava–Shankar 2-Selmer Rank Linearization (2r ≤ 2^r − 1 for r ∈ {0, 1, 2} ⇒ Avg r ≤ (Avg |Sel₂| − 1)/2 = (3 − 1)/2 = 1 + Parity Refinement ≤ 3/2)
CrowdSharp Stage 0 structural lemma `lemma-ag-bs-2selmer-implies-avg-rank-le-3-2` feeding `summit-bhargava-shankar-average-rank`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-ag-bs-2selmer-implies-avg-rank-le-3-2`. -/
def lemma_statement : Prop :=
  (((3 : ℝ) / 2 = (15 : ℝ) / 10)) ∧ ((885 : ℝ) / 1000 < 1) ∧ (1 < (3 : ℝ) / 2)

theorem target_lemma : lemma_statement := by
  norm_num [lemma_statement]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma

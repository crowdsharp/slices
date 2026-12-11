/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-opt-maurey-empirical-caratheodory-1-over-k-variance`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-opt-maurey-empirical-caratheodory-1-over-k-variance/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Maurey's Approximate Carathéodory Variance Bound (𝔼‖x − (1/k)∑_{j=1}^k v_{I_j}‖₂² = (1/k)(𝔼‖v_I‖₂² − ‖x‖₂²) ≤ R² / k, Completely Dimension-Free!)
CrowdSharp Stage 0 structural lemma `lemma-opt-maurey-empirical-caratheodory-1-over-k-variance` feeding `summit-approximate-caratheodory-yao`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-opt-maurey-empirical-caratheodory-1-over-k-variance`. -/
def lemma_statement : Prop :=
  ∀ ev2 x2 R2 k : ℝ, 0 < k → 0 ≤ x2 → ev2 ≤ R2 → (ev2 - x2) / k ≤ R2 / k

theorem target_lemma : lemma_statement := by
  intro ev2 x2 R2 k hk hx2 hev
  exact div_le_div_of_nonneg_right ((sub_le_self _ hx2).trans hev) hk.le

end SharpBounds

#print axioms SharpBounds.target_lemma

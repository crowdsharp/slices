/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-opt-von-neumann-2x2-zero-sum-saddle-value`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-opt-von-neumann-2x2-zero-sum-saddle-value/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# 2×2 Diagonal Matrix Game Exact Saddle-Point Value (Payoff diag(a, b) with a, b > 0 Has Optimal Strategy p* = b/(a+b) & Minimax Value ab/(a+b))
CrowdSharp Stage 0 structural lemma `lemma-opt-von-neumann-2x2-zero-sum-saddle-value` feeding `summit-lp-strong-duality-minimax`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-opt-von-neumann-2x2-zero-sum-saddle-value`. -/
def lemma_statement : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → a * (b / (a + b)) = (a * b) / (a + b) ∧ b * (1 - b / (a + b)) = (a * b) / (a + b)

theorem target_lemma : lemma_statement := by
  intro a b ha hb
  have h := (add_pos ha hb).ne'
  constructor <;> field_simp [h] <;> ring

end SharpBounds

#print axioms SharpBounds.target_lemma

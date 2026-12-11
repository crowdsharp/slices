/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-opt-lp-weak-duality-complementary-slackness`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-opt-lp-weak-duality-complementary-slackness/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/-!
# Linear Programming Weak Duality & Complementary Slackness Optimality Certificate (c^T x − b^T y = (A^T y − ...): If x ≥ 0, s = c − A^T y ≥ 0 and Ax = b Then c^T x − b^T y = s^T x ≥ 0, Zero IFF s^T x = 0!)
CrowdSharp Stage 0 structural lemma `lemma-opt-lp-weak-duality-complementary-slackness` feeding `summit-lp-strong-duality-minimax`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-opt-lp-weak-duality-complementary-slackness`. -/
def lemma_statement : Prop :=
  ∀ x1 x2 s1 s2 : ℝ, 0 ≤ x1 → 0 ≤ x2 → 0 ≤ s1 → 0 ≤ s2 → 0 ≤ s1 * x1 + s2 * x2 ∧ (s1 * x1 + s2 * x2 = 0 → s1 * x1 = 0 ∧ s2 * x2 = 0)

theorem target_lemma : lemma_statement := by
  intro x1 x2 s1 s2 hx1 hx2 hs1 hs2
  have h₁ := mul_nonneg hs1 hx1
  have h₂ := mul_nonneg hs2 hx2
  exact ⟨add_nonneg h₁ h₂, (add_eq_zero_iff_of_nonneg h₁ h₂).mp⟩

end SharpBounds

#print axioms SharpBounds.target_lemma

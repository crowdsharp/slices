/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.lemma_statement : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_statement := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-geom-buser-ricci-zero-quadratic-regime`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-geom-buser-ricci-zero-quadratic-regime/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Ricci-Nonnegative Buser Regime (κ = 0 ⇒ λ₁(M) ≤ 10 h(M)², Constant Ratio 10 / (1/4) = 40)
CrowdSharp Stage 0 structural lemma `lemma-geom-buser-ricci-zero-quadratic-regime` feeding `summit-buser-upper-cheeger-inequality`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-geom-buser-ricci-zero-quadratic-regime`. -/
def lemma_statement : Prop :=
  ((10 : ℝ) / ((1 : ℝ) / 4) = 40) ∧ (∀ h : ℝ, (1 : ℝ) / 4 * h ^ 2 ≤ 10 * h ^ 2)

theorem target_lemma : lemma_statement := by
  refine ⟨by norm_num, ?_⟩
  intro h
  nlinarith only [sq_nonneg h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_lemma

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Stein's Unbiased Risk Reduction Formula for (1 − c/‖X‖²)X (ΔRisk = (2(d−2)c − c²) / r² Maximized at c* = d − 2 With Positive Gain (d−2)²/r² > 0 ∀ d ≥ 3!)
CrowdSharp Stage 0 structural lemma `lemma-opt-james-stein-sure-risk-reduction-identity` feeding `summit-convex-optimization-random-matrices-highdim-stats-frontier`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-opt-james-stein-sure-risk-reduction-identity`. -/
def lemma_statement : Prop :=
  ∀ d c : ℝ, 2 * (d - 2) * c - c ^ 2 = (d - 2) ^ 2 - (c - (d - 2)) ^ 2 ∧ (3 ≤ d → 1 ≤ (d - 2) ^ 2)

theorem target_lemma : lemma_statement := by
  intro d c
  refine ⟨by ring, ?_⟩
  intro hd
  have h : 0 ≤ (d-3)^2 := sq_nonneg _
  nlinarith

end SharpBounds

namespace CrowdSharp.Lemmas

theorem target_lemma : SharpBounds.lemma_statement := SharpBounds.target_lemma

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

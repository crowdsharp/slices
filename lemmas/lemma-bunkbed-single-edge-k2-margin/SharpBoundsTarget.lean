import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Single-Edge Bunkbed K₂ □ K₂ Exact Percolation Margin Identity (`lemma-bunkbed-single-edge-k2-margin`): Proves that on K₂ □ K₂ with horizontal bond retention p ∈ [0, 1] and vertical post probability q ∈ [0, 1] at vertex 1, horizontal connection probability p exceeds diagonal connection probability p · q by p(1 − q) ≥ 0. -/
def lemma_bunkbed_single_edge_k2_margin_spec : Prop :=
  ∀ (p q : ℝ), 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 →
    p * q ≤ p ∧ p - p * q = p * (1 - q)

theorem target_lemma : lemma_bunkbed_single_edge_k2_margin_spec := by
  intro p q hp _ _ hq
  exact ⟨by nlinarith only [mul_nonneg hp (sub_nonneg.mpr hq)],by ring⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

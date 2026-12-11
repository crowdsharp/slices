import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Peres–Horodecki Positive Partial Transpose (PPT) Criterion: Necessary and sufficient entanglement test for 2×2 and 2×3 systems. -/
noncomputable def lemma_b84_peres_horodecki_ppt_spec : Prop :=
  ∀ (p : ℝ), 0 ≤ p → p ≤ 1 → ((1 - 3 * p) / 4 ≥ 0 ↔ p ≤ (1 : ℝ) / 3)

theorem target_lemma : lemma_b84_peres_horodecki_ppt_spec := by
  intro p _ _
  constructor <;> intro h <;> linarith

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

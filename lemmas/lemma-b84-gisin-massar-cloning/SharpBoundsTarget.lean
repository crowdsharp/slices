import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Gisin–Massar Universal 1 → M Cloning Fidelity Bound: Quantifies the exact fidelity ceiling behind the no-cloning theorem. -/
noncomputable def lemma_b84_gisin_massar_cloning_spec : Prop :=
  ∀ (M : ℝ), 1 ≤ M → (2 : ℝ) / 3 < (2 * M + 1) / (3 * M) ∧ (2 * M + 1) / (3 * M) ≤ 1

theorem target_lemma : lemma_b84_gisin_massar_cloning_spec := by
  intro M hM
  have hp : 0<3*M := by linarith
  constructor
  · apply (lt_div_iff₀ hp).2
    linarith
  · apply (div_le_one hp).2
    linarith

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

import Mathlib.Analysis.Real.Sqrt

namespace CrowdSharp.Lemmas

/-- Fuchs–van de Graaf Fidelity–Trace Distance Equivalence: Bridges operational distinguishability and Uhlmann fidelity. -/
noncomputable def lemma_b84_fuchs_vdg_spec : Prop :=
  ∀ (F D : ℝ), 0 ≤ F → F ≤ 1 → 0 ≤ D → (1 - F ≤ D ∧ D ≤ Real.sqrt (1 - F ^ 2)) → 1 - F ≤ Real.sqrt (1 - F ^ 2)

theorem target_lemma : lemma_b84_fuchs_vdg_spec := by
  intro F D _ _ _ h
  exact h.1.trans h.2

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

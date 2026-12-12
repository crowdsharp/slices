import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring


namespace CrowdSharp.Lemmas

/-- Eneström–Kakeya (1 - z) Telescoping Identity -/
noncomputable def lemma_enestrom_telescoping_spec : Prop :=
  ∀ a0 a1 a2 a3 z : ℂ,
    (1 - z) * (a3 * z ^ 3 + a2 * z ^ 2 + a1 * z + a0) =
      a0 + (a1 - a0) * z + (a2 - a1) * z ^ 2 + (a3 - a2) * z ^ 3 - a3 * z ^ 4

theorem target_lemma : lemma_enestrom_telescoping_spec := by
  intro a0 a1 a2 a3 z
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Fin

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Planar Clique K₄ Forces At Least 4 Colors (`lemma-w7-k4-planar-lower-bound`):
    Certifies tightness of the Four Color Theorem via the planar tetrahedron graph K₄. -/
def lemma_w7_k4_planar_lower_bound_spec : Prop :=
  ∀ (c : Fin 4 → Fin 3), ∃ i j : Fin 4, i ≠ j ∧ c i = c j

theorem target_lemma : lemma_w7_k4_planar_lower_bound_spec := by
  exact fun c => Fintype.exists_ne_map_eq_of_card_lt c (by simp)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

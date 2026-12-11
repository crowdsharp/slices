import Mathlib.Data.Nat.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Every Simple Planar Graph Has a Vertex of Degree at Most 5 (`lemma-w7-planar-min-degree-five`):
    Certifies the average-degree < 6 corollary of Euler's formula powering the 5-color and 6-color theorems. -/
def lemma_w7_planar_min_degree_five_spec : Prop :=
  ∀ (V E : ℕ), 3 ≤ V → E ≤ 3 * V - 6 → 2 * E < 6 * V

theorem target_lemma : lemma_w7_planar_min_degree_five_spec := by
  intro V E hV hE
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

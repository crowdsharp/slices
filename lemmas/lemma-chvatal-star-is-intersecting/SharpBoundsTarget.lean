import Mathlib.Data.Finset.Lattice.Basic
import Mathlib.Data.Finset.Filter

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Every Principal Star {A ∈ D : i ∈ A} Is Pairwise Intersecting (`lemma-chvatal-star-is-intersecting`):
    Certifies that every principal star centered at i ∈ Fin n forms a valid intersecting subfamily of D. -/
def lemma_chvatal_star_is_intersecting_spec : Prop :=
  ∀ (n : ℕ) (D : Finset (Finset (Fin n))) (i : Fin n),
    ∀ A ∈ D.filter (fun S => i ∈ S), ∀ B ∈ D.filter (fun S => i ∈ S),
      (A ∩ B).Nonempty

theorem target_lemma : lemma_chvatal_star_is_intersecting_spec := by
  intro n D i A hA B hB
  exact ⟨i, Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hA).2,(Finset.mem_filter.mp hB).2⟩⟩

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

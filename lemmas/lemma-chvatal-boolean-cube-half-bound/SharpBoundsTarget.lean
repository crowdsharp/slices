import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.BooleanAlgebra

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Complement-Pair Bound: Every Intersecting Family in 2^[n] Has |F| ≤ 2^(n−1) (`lemma-chvatal-boolean-cube-half-bound`):
    Proves by pairing each subset A with its complement A^c that no intersecting family in 2^[n] can exceed half the cube. -/
def lemma_chvatal_boolean_cube_half_bound_spec : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    1 ≤ n → (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) →
    2 * F.card ≤ 2 ^ n

theorem target_lemma : lemma_chvatal_boolean_cube_half_bound_spec := by
  intro n F hn intersecting
  let G : Finset (Finset (Fin n)) := F.image (fun A => Aᶜ)
  have hd : Disjoint F G := by
    apply Finset.disjoint_left.mpr
    intro A hA hG
    obtain ⟨B,hB,rfl⟩ := Finset.mem_image.mp hG
    obtain ⟨i,hi⟩ := intersecting B hB Bᶜ hA
    simpa using hi
  have hc : G.card = F.card := Finset.card_image_of_injective _ compl_injective
  have ht := Finset.card_le_univ (F ∪ G)
  rw [Finset.card_union_of_disjoint hd, hc, Fintype.card_finset, Fintype.card_fin] at ht
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

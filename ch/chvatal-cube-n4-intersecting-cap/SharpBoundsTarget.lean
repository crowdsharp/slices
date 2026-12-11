import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Boolean Cube 2^[4] Maximum Intersecting Family Cardinality (|F| ≤ C = 8) (`chvatal-cube-n4-intersecting-cap`):
    Exact maximum cardinality C = 8 of an intersecting family of subsets of Fin 4, attained by every 1-star. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (F : Finset (Finset (Fin 4))),
    (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) → (F.card : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
private theorem cubeBound (n : ℕ) (F : Finset (Finset (Fin n)))
    (intersecting : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) : 2 * F.card ≤ 2 ^ n := by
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

theorem target_bound : target_pred (8) := by
  refine ⟨by norm_num, ?_⟩
  intro F h
  have hh := cubeBound 4 F h
  have hnat : F.card ≤ 8 := by omega
  exact_mod_cast hnat
end SharpBounds

#print axioms SharpBounds.target_bound

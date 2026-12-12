import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Number of linear extensions of the 3-element V-poset (`0 < 1, 0 < 2`): `2 ≥ C`. -/
def target_pred (C : ℝ) : Prop :=
  ∀ S : Finset (Equiv.Perm (Fin 3)),
    (∀ σ, σ ∈ S ↔ σ 0 < σ 1 ∧ σ 0 < σ 2) → C ≤ (S.card : ℝ)

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (2) := by
  classical
  intro S hS
  let e : Equiv.Perm (Fin 3) := Equiv.refl _
  let f : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have he : e ∈ S := (hS e).2 (by decide)
  have hf : f ∈ S := (hS f).2 (by decide)
  have hen : e ≠ f := by
    intro h
    have h1 : (1 : Fin 3) = 2 := by simpa [e,f] using congrArg (fun g : Equiv.Perm (Fin 3) => g 1) h
    exact (by decide : (1 : Fin 3) ≠ 2) h1
  have hsubset : ({e,f}:Finset _) ⊆ S := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨he,hf⟩
  have hcard := Finset.card_le_card hsubset
  rw [Finset.card_insert_of_notMem (by simpa using hen),Finset.card_singleton] at hcard
  exact_mod_cast hcard

end SharpBounds

#print axioms SharpBounds.target_bound

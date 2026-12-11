import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Second Dedekind number `M(2) = 6`: number of antichains in `Finset (Fin 2)`. -/
def target_pred (C : ℝ) : Prop :=
  ∀ S : Finset (Finset (Finset (Fin 2))),
    (∀ 𝒜, 𝒜 ∈ S ↔ ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ⊆ B → A = B) → C ≤ (S.card : ℝ)

end SharpBounds

namespace SharpBounds

private def family0 : Finset (Finset (Fin 2)) := ∅
private def family1 : Finset (Finset (Fin 2)) := {∅}
private def family2 : Finset (Finset (Fin 2)) := {{0}}
private def family3 : Finset (Finset (Fin 2)) := {{1}}
private def family4 : Finset (Finset (Fin 2)) := {{0},{1}}
private def family5 : Finset (Finset (Fin 2)) := {{0,1}}

private def candidates : Finset (Finset (Finset (Fin 2))) := { family0, family1, family2, family3, family4, family5 }

theorem target_bound : target_pred (6 : ℝ) := by
  intro S hS
  have hc : candidates.card = 6 := by decide +kernel
  have hsub : candidates ⊆ S := by
    intro F hF
    apply (hS F).mpr
    simp only [candidates,Finset.mem_insert,Finset.mem_singleton] at hF
    rcases hF with rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have h := Finset.card_le_card hsub
  rw [hc] at h
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

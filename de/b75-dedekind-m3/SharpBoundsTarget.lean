import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Third Dedekind number `M(3) = 20`: number of antichains in `Finset (Fin 3)`. -/
def target_pred (C : ℝ) : Prop :=
  ∀ S : Finset (Finset (Finset (Fin 3))),
    (∀ 𝒜, 𝒜 ∈ S ↔ ∀ A ∈ 𝒜, ∀ B ∈ 𝒜, A ⊆ B → A = B) → C ≤ (S.card : ℝ)

end SharpBounds

namespace SharpBounds

private def family0 : Finset (Finset (Fin 3)) := ∅
private def family1 : Finset (Finset (Fin 3)) := {∅}
private def family2 : Finset (Finset (Fin 3)) := {{0}}
private def family3 : Finset (Finset (Fin 3)) := {{1}}
private def family4 : Finset (Finset (Fin 3)) := {{0},{1}}
private def family5 : Finset (Finset (Fin 3)) := {{0,1}}
private def family6 : Finset (Finset (Fin 3)) := {{2}}
private def family7 : Finset (Finset (Fin 3)) := {{0},{2}}
private def family8 : Finset (Finset (Fin 3)) := {{1},{2}}
private def family9 : Finset (Finset (Fin 3)) := {{0},{1},{2}}
private def family10 : Finset (Finset (Fin 3)) := {{0,1},{2}}
private def family11 : Finset (Finset (Fin 3)) := {{0,2}}
private def family12 : Finset (Finset (Fin 3)) := {{1},{0,2}}
private def family13 : Finset (Finset (Fin 3)) := {{0,1},{0,2}}
private def family14 : Finset (Finset (Fin 3)) := {{1,2}}
private def family15 : Finset (Finset (Fin 3)) := {{0},{1,2}}
private def family16 : Finset (Finset (Fin 3)) := {{0,1},{1,2}}
private def family17 : Finset (Finset (Fin 3)) := {{0,2},{1,2}}
private def family18 : Finset (Finset (Fin 3)) := {{0,1},{0,2},{1,2}}
private def family19 : Finset (Finset (Fin 3)) := {{0,1,2}}

private def candidates : Finset (Finset (Finset (Fin 3))) := { family0, family1, family2, family3, family4, family5, family6, family7, family8, family9, family10, family11, family12, family13, family14, family15, family16, family17, family18, family19 }

theorem target_bound : target_pred (20 : ℝ) := by
  intro S hS
  have hc : candidates.card = 20 := by decide +kernel
  have hsub : candidates ⊆ S := by
    intro F hF
    apply (hS F).mpr
    simp only [candidates,Finset.mem_insert,Finset.mem_singleton] at hF
    rcases hF with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have h := Finset.card_le_card hsub
  rw [hc] at h
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

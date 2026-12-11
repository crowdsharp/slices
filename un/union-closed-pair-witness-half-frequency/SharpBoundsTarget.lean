import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Lemmas

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Union-Closed Singleton/2-Set Witness Exact Half-Frequency Constant (C = 1/2) (`union-closed-pair-witness-half-frequency`):
    Exact 1/2 frequency lower bound for union-closed families containing a 1-element or 2-element set. -/
def target_prop (C : ℝ) : Prop :=
  C ≤ 1 / 2 ∧
  ∀ {α : Type} [DecidableEq α] (F : Finset (Finset α)) (x : α),
    ({x} : Finset α) ∈ F →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    C * (F.card : ℝ) ≤ ((F.filter (fun A => x ∈ A)).card : ℝ)

end SharpBounds

namespace SharpBounds
private theorem halfCount {α : Type} [DecidableEq α] (F : Finset (Finset α)) (x : α)
    (hx : ({x} : Finset α) ∈ F) (hUnion : ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) :
    F.card ≤ 2 * (F.filter (fun A => x ∈ A)).card := by
  classical
  let missing := F.filter (fun A => x ∉ A)
  let containing := F.filter (fun A => x ∈ A)
  have hcount : missing.card ≤ containing.card := by
    apply Finset.card_le_card_of_injOn (fun A => insert x A)
    · intro A hA
      change A ∈ F.filter (fun A => x ∉ A) at hA
      apply Finset.mem_filter.mpr
      refine ⟨?_, Finset.mem_insert_self _ _⟩
      simpa only [Finset.singleton_union] using hUnion {x} hx A (Finset.mem_filter.mp hA).1
    · intro A hA B hB e
      change A ∈ F.filter (fun A => x ∉ A) at hA
      change B ∈ F.filter (fun A => x ∉ A) at hB
      have ee := congrArg (fun S : Finset α => S.erase x) e
      rwa [Finset.erase_insert (Finset.mem_filter.mp hA).2,
        Finset.erase_insert (Finset.mem_filter.mp hB).2] at ee
  have hsplit : containing.card + missing.card = F.card :=
    Finset.card_filter_add_card_filter_not (s := F) (p := fun A => x ∈ A)
  change F.card ≤ 2 * containing.card
  omega

theorem target_bound : target_prop (1/2) := by
  refine ⟨le_rfl, ?_⟩
  intro α _ F x hx hUnion
  have hf := halfCount F x hx hUnion
  have hcast : (F.card : ℝ) ≤ 2 * ((F.filter (fun A => x ∈ A)).card : ℝ) := by exact_mod_cast hf
  linarith only [hcast]
end SharpBounds

#print axioms SharpBounds.target_bound

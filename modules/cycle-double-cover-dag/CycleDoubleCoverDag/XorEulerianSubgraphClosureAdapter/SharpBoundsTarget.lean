import CycleDoubleCoverDag.Specs
import Mathlib.Data.Finset.SymmDiff

open scoped Classical

namespace CycleDoubleCoverDag.XorEulerianSubgraphClosureAdapter


theorem xor_eulerian_closure_ok : CycleDoubleCoverDag.Specs.XorEulerianSubgraphClosureAdapterSpec := by
  classical
  intro n m u v c₁ c₂ _ h₁ h₂ x
  let A := Finset.univ.filter (fun e : Fin m => c₁ e = true ∧ (u e = x ∨ v e = x))
  let B := Finset.univ.filter (fun e : Fin m => c₂ e = true ∧ (u e = x ∨ v e = x))
  have hA : Even A.card := h₁ x
  have hB : Even B.card := h₂ x
  have filter_eq :
      (Finset.univ.filter (fun e : Fin m => xor (c₁ e) (c₂ e) = true ∧
        (u e = x ∨ v e = x))) = symmDiff A B := by
    ext e
    by_cases hx : u e = x ∨ v e = x <;>
      cases ha : c₁ e <;> cases hb : c₂ e <;>
      simp [A, B, ha, hb, hx, symmDiff, xor]
  rw [filter_eq]
  have hAB := Finset.card_sdiff_add_card_inter A B
  have hBA := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm B] at hBA
  change Even ((A \ B) ∪ (B \ A)).card
  rw [Finset.card_union_of_disjoint disjoint_sdiff_sdiff]
  rw [Nat.even_iff] at *
  omega

end CycleDoubleCoverDag.XorEulerianSubgraphClosureAdapter

import BergeFulkerson6matchingsDag.Specs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

open scoped Classical

namespace BergeFulkerson6matchingsDag.TaitThreeEdgeColorableEliminator


theorem tait_three_edge_colorable_bf_ok : BergeFulkerson6matchingsDag.Specs.TaitThreeEdgeColorableEliminatorSpec := by
  intro n m u v P₀ P₁ P₂ h₀ h₁ h₂ hpart
  let M (r : Fin 6) (e : Fin m) : Bool := ![P₀ e, P₀ e, P₁ e, P₁ e, P₂ e, P₂ e] r
  refine ⟨M, ?_, ?_⟩
  · intro r x
    fin_cases r <;> first | exact h₀ x | exact h₁ x | exact h₂ x
  · intro e
    change ((Finset.univ : Finset (Fin 6)).filter
      (fun r : Fin 6 => (![P₀ e, P₀ e, P₁ e, P₁ e, P₂ e, P₂ e] : Fin 6 → Bool) r = true)).card = 2
    rcases hpart e with ⟨he₀, he₁, he₂⟩ | ⟨he₀, he₁, he₂⟩ | ⟨he₀, he₁, he₂⟩ <;>
      rw [he₀, he₁, he₂] <;> decide

end BergeFulkerson6matchingsDag.TaitThreeEdgeColorableEliminator

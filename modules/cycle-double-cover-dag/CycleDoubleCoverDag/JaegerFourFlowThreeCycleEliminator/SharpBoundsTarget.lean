import CycleDoubleCoverDag.Specs
import Mathlib.Tactic.FinCases

namespace CycleDoubleCoverDag.JaegerFourFlowThreeCycleEliminator

open Specs

/- The finite incidence check adapts verified CrowdSharp lemma 1785. -/
private def parityRow (i : Fin 3) (a b : Bool) : Bool :=
  if i = 0 then a else if i = 1 then b else xor a b

private theorem twice : ∀ a b : Bool, a = true ∨ b = true →
    (Finset.univ.filter (fun i : Fin 3 => parityRow i a b = true)).card = 2 := by decide

theorem jaeger_four_flow_cdc_ok : JaegerFourFlowThreeCycleEliminatorSpec := by
  intro hxor n m u v f₁ f₂ hloop h₁ h₂ hcover
  refine ⟨3, fun i e => parityRow i (f₁ e) (f₂ e), ?_, fun e => twice _ _ (hcover e)⟩
  intro i
  fin_cases i
  · exact h₁
  · exact h₂
  · exact hxor n m u v f₁ f₂ hloop h₁ h₂

#print axioms jaeger_four_flow_cdc_ok

end CycleDoubleCoverDag.JaegerFourFlowThreeCycleEliminator

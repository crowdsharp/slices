import FejesTothSausageDag.Specs
import Mathlib.Tactic.Linarith

namespace FejesTothSausageDag.ThreePlusBallsOriginAnchoredSausageGate

open Specs

theorem k1_plus_5d_sausage_gate_ok : ThreePlusBallsOriginAnchoredSausageGateSpec := by
  intro htwo htrans hrest k c hc
  by_cases hk : k = 0
  · subst k
    exact htwo c hc
  · let c₀ (i : Fin (k + 2)) (a : Fin 5) := c i a + (-c 0 a)
    have horigin : ∀ a, c₀ 0 a = 0 := by intro a; simp [c₀]
    have hsep : ∀ i j, i ≠ j → 4 ≤ ∑ a : Fin 5, (c₀ i a - c₀ j a)^2 := by
      intro i j hij
      simpa only [c₀, add_sub_add_right_eq_sub] using hc i j hij
    exact (hrest k c₀ (by omega) horigin hsep).trans_eq (htrans k c (fun a => -c 0 a))

#print axioms k1_plus_5d_sausage_gate_ok

end FejesTothSausageDag.ThreePlusBallsOriginAnchoredSausageGate

import Tutte5flowDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open scoped Classical

namespace Tutte5flowDag.TwoTernaryFlowsToFourFlowAdapter


theorem two_ternary_to_4flow_ok : Tutte5flowDag.Specs.TwoTernaryFlowsToFourFlowAdapterSpec := by
  intro n m u v f g hf hg h
  refine ⟨fun e => f e + 2*g e, ?_, ?_⟩
  · intro e
    obtain ⟨h₁, h₂, hn⟩ := h e
    obtain ⟨loF, hiF⟩ := abs_le.mp h₁
    obtain ⟨loG, hiG⟩ := abs_le.mp h₂
    dsimp only
    constructor
    · omega
    · exact abs_lt.mpr ⟨by omega, by omega⟩
  · intro x
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hf x, hg x]

end Tutte5flowDag.TwoTernaryFlowsToFourFlowAdapter

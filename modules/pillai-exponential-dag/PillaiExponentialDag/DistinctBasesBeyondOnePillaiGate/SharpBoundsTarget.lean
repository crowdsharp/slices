import PillaiExponentialDag.Specs

open scoped Classical

namespace PillaiExponentialDag.DistinctBasesBeyondOnePillaiGate


theorem distinct_bases_pillai_gate_ok : PillaiExponentialDag.Specs.DistinctBasesBeyondOnePillaiGateSpec := by
  intro squares sameBase catalan tail c hc
  change Set.Finite (Specs.pillaiSolSet c)
  by_cases h : c = 1
  · subst c
    exact catalan
  refine ((squares c hc).union ((sameBase c hc).union (tail c (by omega)))).subset ?_
  intro q hq
  by_cases he : q.1 = q.2.1
  · exact Or.inr (Or.inl ⟨hq, he⟩)
  by_cases hs : q.2.2.1 = 2 ∧ q.2.2.2 = 2
  · exact Or.inl ⟨hq, hs⟩
  · exact Or.inr (Or.inr ⟨hq, he, hs⟩)

end PillaiExponentialDag.DistinctBasesBeyondOnePillaiGate

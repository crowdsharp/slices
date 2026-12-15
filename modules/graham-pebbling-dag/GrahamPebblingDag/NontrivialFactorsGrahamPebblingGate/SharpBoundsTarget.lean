import GrahamPebblingDag.Specs

namespace GrahamPebblingDag.NontrivialFactorsGrahamPebblingGate

open Specs

/-- The two singleton cases leave only pairs of factors with at least two vertices. -/
theorem m2_n2_graham_pebbling_gate_ok : NontrivialFactorsGrahamPebblingGateSpec := by
  intro left right large m n PG PH adjG adjH hm hn hg₁ hg₂ hh₁ hh₂ hgconn hhconn hg hh
  by_cases h₁ : m = 1
  · subst m
    exact left n PG PH adjG adjH hn hg hh
  by_cases h₂ : n = 1
  · subst n
    exact right m PG PH adjG adjH hm hg hh
  exact large m n PG PH adjG adjH (by omega) (by omega) hg₁ hg₂ hh₁ hh₂ hgconn hhconn hg hh

#print axioms m2_n2_graham_pebbling_gate_ok

end GrahamPebblingDag.NontrivialFactorsGrahamPebblingGate

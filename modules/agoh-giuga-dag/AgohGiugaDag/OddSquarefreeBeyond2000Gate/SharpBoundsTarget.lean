import AgohGiugaDag.Specs

open scoped Classical

namespace AgohGiugaDag.OddSquarefreeBeyond2000Gate


theorem odd_squarefree_giuga_gate_ok : AgohGiugaDag.Specs.OddSquarefreeBeyond2000GateSpec := by

  intro prime shape pre tail n hn
  change Specs.IsGiugaMatch n ↔ Nat.Prime n
  refine ⟨?_,prime n⟩
  intro h
  by_cases hs : n≤2000
  · exact pre n hn hs h
  by_contra hc
  obtain ⟨ho,hq⟩ := shape n (by omega) hc h
  exact hc (tail n (by omega) ho hq h)


end AgohGiugaDag.OddSquarefreeBeyond2000Gate

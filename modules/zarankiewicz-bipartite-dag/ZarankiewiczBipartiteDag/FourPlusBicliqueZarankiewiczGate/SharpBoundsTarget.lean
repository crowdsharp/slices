import ZarankiewiczBipartiteDag.Specs

open scoped Classical

namespace ZarankiewiczBipartiteDag.FourPlusBicliqueZarankiewiczGate


theorem four_plus_zarankiewicz_gate_ok : ZarankiewiczBipartiteDag.Specs.FourPlusBicliqueZarankiewiczGateSpec := by
  intro h2 h3 _ hrest s hs
  by_cases e2 : s = 2
  · subst s
    exact h2
  by_cases e3 : s = 3
  · subst s
    exact h3
  exact hrest s (by omega)

end ZarankiewiczBipartiteDag.FourPlusBicliqueZarankiewiczGate

import LoeblKomlosSosDag.Specs

namespace LoeblKomlosSosDag.FourPlusNonStarMedianDegreeLksGate

open Specs

theorem k4_nonstar_lks_gate_ok : FourPlusNonStarMedianDegreeLksGateSpec := by
  classical
  intro hmin hstar hsmall htail n k G T hn hk hc htree hhalf
  by_cases h3 : k ≤ 3
  · exact hsmall hstar n k G T hn hk h3 hc htree hhalf
  by_cases hh : ∃ hub : Fin k, ∀ u : Fin k, u ≠ hub → T.Adj hub u
  · exact hstar n k G T hn hk hc htree hh hhalf
  by_cases hd : ∀ v : Fin n, k - 1 ≤ G.degree v
  · exact hmin n k G T hn hk hc htree hd
  obtain ⟨v, hv⟩ := not_forall.mp hd
  exact htail n k G T hn (by omega) hc htree hh ⟨v, lt_of_not_ge hv⟩ hhalf

#print axioms k4_nonstar_lks_gate_ok

end LoeblKomlosSosDag.FourPlusNonStarMedianDegreeLksGate

import GilbertPollakSteinerDag.Specs

open scoped Classical

namespace GilbertPollakSteinerDag.FourPlusTerminalsGilbertPollakGate


theorem n4_plus_gilbert_pollak_gate_ok : GilbertPollakSteinerDag.Specs.FourPlusTerminalsGilbertPollakGateSpec := by
  intro hZero hThree _ hLarge n k X pt E hn hPts hConn
  by_cases hk : k = 0
  · exact hZero n k X pt E hn (Or.inl hk) hPts hConn
  by_cases hTwo : n = 2
  · exact hZero n k X pt E hn (Or.inr hTwo) hPts hConn
  by_cases hThird : n = 3
  · subst n
    exact hThree k X pt E hPts hConn
  exact hLarge n k X pt E (by omega) (by omega) hPts hConn

end GilbertPollakSteinerDag.FourPlusTerminalsGilbertPollakGate

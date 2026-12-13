import OdlyzkoDiscriminantsDag.Specs
import Mathlib.Tactic.Linarith

namespace OdlyzkoDiscriminantsDag.LargeEpsilonOdlyzkoEliminator

open Specs

theorem large_eps_odlyzko_ok : LargeEpsilonOdlyzkoEliminatorSpec := by
  intro hfloor ε hε K _ _
  refine le_trans ?_ (hfloor K).2
  linarith only [hε]

#print axioms large_eps_odlyzko_ok

end OdlyzkoDiscriminantsDag.LargeEpsilonOdlyzkoEliminator

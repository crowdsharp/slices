import BellmanFordKarpDag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

open scoped Classical

namespace BellmanFordKarpDag.FinWalkTelescopingDiffAdapter


theorem fin_walk_telescope_ok : BellmanFordKarpDag.Specs.FinWalkTelescopingDiffAdapterSpec := by
  intro k g
  rw [Finset.sum_sub_distrib]
  linarith only [Fin.sum_univ_succ g, Fin.sum_univ_castSucc g]

end BellmanFordKarpDag.FinWalkTelescopingDiffAdapter

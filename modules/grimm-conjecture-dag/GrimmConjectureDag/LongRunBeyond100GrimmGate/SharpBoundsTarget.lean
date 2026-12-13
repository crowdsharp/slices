import GrimmConjectureDag.Specs

namespace GrimmConjectureDag.LongRunBeyond100GrimmGate

open Specs

theorem long_run_beyond_100_grimm_gate_ok : LongRunBeyond100GrimmGateSpec := by
  intro hshort hprefix _ htail n k hn hk hcomp
  by_cases hk3 : k ≤ 3
  · exact hshort n k hn hk hk3 hcomp
  by_cases hn100 : n ≤ 100
  · exact hprefix n k hn hn100 hk hcomp
  exact htail n k (by omega) (by omega) hcomp

#print axioms long_run_beyond_100_grimm_gate_ok

end GrimmConjectureDag.LongRunBeyond100GrimmGate

import SplayDynamicOptDag.Specs

open scoped Classical

namespace SplayDynamicOptDag.GreedyFutureOnlineArboralOptimalityGate


theorem greedy_future_arboral_gate_ok : SplayDynamicOptDag.Specs.GreedyFutureOnlineArboralOptimalityGateSpec := by
  rintro hsmall hfloor hbounded ⟨K, hK, hlarge⟩
  refine ⟨K, by omega, fun n m hn hm => ?_⟩
  by_cases hb : n ≤ K
  · exact hbounded hfloor K n m (by omega) hn hb hm
  · by_cases he : m ≤ 2
    · obtain ⟨policy, hcausal, hsolve⟩ := hsmall.2 n m hn hm (Or.inr he)
      refine ⟨policy, hcausal, fun X => ?_⟩
      obtain ⟨hArb, hcost⟩ := hsolve X
      exact ⟨hArb, fun Y hY hSat =>
        (hcost Y hY hSat).trans
          (Nat.add_le_add (Nat.mul_le_mul_right _ hK) (Nat.mul_le_mul_right _ hK))⟩
    · exact hlarge n m (by omega) (by omega)

end SplayDynamicOptDag.GreedyFutureOnlineArboralOptimalityGate

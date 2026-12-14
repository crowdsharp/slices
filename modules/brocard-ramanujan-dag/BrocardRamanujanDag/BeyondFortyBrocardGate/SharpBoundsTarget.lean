import BrocardRamanujanDag.Specs

open scoped Classical

namespace BrocardRamanujanDag.BeyondFortyBrocardGate


theorem beyond_forty_brocard_gate_ok : BrocardRamanujanDag.Specs.BeyondFortyBrocardGateSpec := by

  intro pre splitC exclude tail n m hn he
  by_cases h : n ≤ 40
  · exact pre n m hn h he
  · obtain ⟨_,ho,hc,_⟩ := splitC n m (by omega) he
    exact (tail n m (by omega) ho hc (fun p hp hpN => exclude n m p hn he hp hpN) he).elim


end BrocardRamanujanDag.BeyondFortyBrocardGate

import FranklUnionClosedDag.Specs

open scoped Classical

namespace FranklUnionClosedDag.SparseMinCardThreeGate


theorem sparse_min_card_three_gate_ok : FranklUnionClosedDag.Specs.SparseMinCardThreeGateSpec := by

  intro smallMember dense smallUniverse frontier n fam hne hclosed
  by_cases hn : n ≤ 4
  · exact smallUniverse n fam hn hne hclosed
  by_cases hm : ∃ s ∈ fam, s.Nonempty ∧ s.card ≤ 2
  · exact smallMember n fam hclosed hm
  by_cases hd : n * fam.card ≤ 2 * (∑ a ∈ fam, a.card)
  · exact dense n fam (by omega) hd
  apply frontier n fam (by omega) hne ?_ (by omega) hclosed
  intro s hs hnonempty
  by_contra! h
  exact hm ⟨s, hs, hnonempty, by omega⟩


end FranklUnionClosedDag.SparseMinCardThreeGate

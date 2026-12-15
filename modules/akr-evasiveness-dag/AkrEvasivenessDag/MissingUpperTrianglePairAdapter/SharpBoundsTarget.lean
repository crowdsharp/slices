import AkrEvasivenessDag.Specs

namespace AkrEvasivenessDag.MissingUpperTrianglePairAdapter

open AkrEvasivenessDag.Specs

theorem missing_pair_akr_ok : MissingUpperTrianglePairAdapterSpec := by
  classical
  intro n Q _ _ hcount
  by_contra! h
  have contains : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)) ⊆ Q := by
    intro p hp
    exact h p.1 p.2 (Finset.mem_filter.mp hp).2
  have le := Finset.card_le_card contains
  rw [Fintype.card_product_filter_lt, Fintype.card_fin] at le
  exact (not_le.mpr hcount) le

#print axioms missing_pair_akr_ok

end AkrEvasivenessDag.MissingUpperTrianglePairAdapter

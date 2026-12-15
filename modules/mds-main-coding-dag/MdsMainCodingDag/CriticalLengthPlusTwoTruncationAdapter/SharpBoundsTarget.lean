import MdsMainCodingDag.Specs

namespace MdsMainCodingDag.CriticalLengthPlusTwoTruncationAdapter

open Specs

theorem critical_length_trunc_mds_ok : CriticalLengthPlusTwoTruncationAdapterSpec := by
  intro F _ n m k G hm hG
  let e := Fin.castLEEmb hm
  refine ⟨G.submatrix id e, fun cols => ?_⟩
  exact hG (cols.trans e)

#print axioms critical_length_trunc_mds_ok

end MdsMainCodingDag.CriticalLengthPlusTwoTruncationAdapter

import ErdosKoRadoDag.Specs
import Mathlib.Combinatorics.SetFamily.KruskalKatona

open scoped Classical

namespace ErdosKoRadoDag.ReductionGate


theorem reduction_gate_ok : ErdosKoRadoDag.Specs.ReductionGateSpec := by
  classical
  intro _ _ _ n k F _ hk hsize hinter
  refine Finset.erdos_ko_rado (fun A hA B hB hd => ?_) hsize (by omega)
  have h := hinter A hA B hB
  rw [Finset.disjoint_iff_inter_eq_empty.mp hd] at h
  exact Finset.not_nonempty_empty h

end ErdosKoRadoDag.ReductionGate

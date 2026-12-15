import MaureyCaratheodoryDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

open scoped Classical

namespace MaureyCaratheodoryDag.ReductionGate


theorem reduction_gate_ok : MaureyCaratheodoryDag.Specs.ReductionGateSpec := by
  classical
  intro variance minimum m d k R v w hm hd hk hR hnorm hw hmass
  let W (idx : Fin k → Fin m) := ∏ t : Fin k, w (idx t)
  have hW : (∑ idx : Fin k → Fin m, W idx) = 1 := by
    unfold W
    rw [← Fintype.piFinset_univ]
    have h := Finset.sum_prod_piFinset (ι := Fin k) (Finset.univ : Finset (Fin m)) (fun _ j => w j)
    rw [h]
    simp [hmass]
  exact minimum m k W _ _ hm
    (fun idx => Finset.prod_nonneg (fun _ _ => hw _)) hW
    (variance m d k R v w hm hd hk hR hnorm hw hmass)

end MaureyCaratheodoryDag.ReductionGate

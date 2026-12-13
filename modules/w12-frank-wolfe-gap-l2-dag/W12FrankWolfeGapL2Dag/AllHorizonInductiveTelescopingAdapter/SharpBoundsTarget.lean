import W12FrankWolfeGapL2Dag.Specs
import Mathlib.Tactic.Linarith

namespace W12FrankWolfeGapL2Dag.AllHorizonInductiveTelescopingAdapter

theorem fw_induct_telescope_ok : W12FrankWolfeGapL2Dag.Specs.AllHorizonInductiveTelescopingAdapterSpec := by
  intro K A hbase hstep
  induction K with
  | zero => exact hbase
  | succ K ih =>
    have hK := ih (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
    have hnext := hstep K (Nat.lt_succ_self K)
    rw [Nat.cast_succ]
    linarith only [hK, hnext]

#print axioms fw_induct_telescope_ok

end W12FrankWolfeGapL2Dag.AllHorizonInductiveTelescopingAdapter

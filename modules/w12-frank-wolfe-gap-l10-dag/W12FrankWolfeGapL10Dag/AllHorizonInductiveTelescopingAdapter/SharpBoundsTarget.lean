import W12FrankWolfeGapL10Dag.Specs
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W12FrankWolfeGapL10Dag.AllHorizonInductiveTelescopingAdapter


theorem fw_induct_telescope_ok : W12FrankWolfeGapL10Dag.Specs.AllHorizonInductiveTelescopingAdapterSpec := by
  intro K A hbase hstep
  induction K with
  | zero => exact hbase
  | succ K ih =>
    have hK := ih (fun j hj => hstep j (Nat.lt_succ_of_lt hj))
    have hnext := hstep K (Nat.lt_succ_self K)
    push_cast
    linarith only [hK, hnext]

end W12FrankWolfeGapL10Dag.AllHorizonInductiveTelescopingAdapter

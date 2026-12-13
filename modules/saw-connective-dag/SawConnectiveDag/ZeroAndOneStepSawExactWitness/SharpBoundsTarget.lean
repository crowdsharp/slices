import SawConnectiveDag.Specs

open scoped Classical

namespace SawConnectiveDag.ZeroAndOneStepSawExactWitness


theorem saw_c0_1_c1_4_ok : SawConnectiveDag.Specs.ZeroAndOneStepSawExactWitnessSpec := by
  constructor <;> decide

end SawConnectiveDag.ZeroAndOneStepSawExactWitness

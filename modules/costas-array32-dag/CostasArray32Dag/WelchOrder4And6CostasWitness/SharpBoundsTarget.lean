import CostasArray32Dag.Specs
import Mathlib.Data.Fin.VecNotation

open scoped Classical

namespace CostasArray32Dag.WelchOrder4And6CostasWitness

open CostasArray32Dag.Specs
set_option maxRecDepth 2048 in
theorem welch_order4_6_costas_ok : CostasArray32Dag.Specs.WelchOrder4And6CostasWitnessSpec := by
  refine ⟨⟨![0, 1, 3, 2], ?_, ?_⟩, ⟨![0, 2, 1, 5, 3, 4], ?_, ?_⟩⟩
  · constructor <;> decide
  · decide
  · constructor <;> decide
  · decide

end CostasArray32Dag.WelchOrder4And6CostasWitness

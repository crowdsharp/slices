import SternOtherGoldbachDag.Specs

open scoped Classical

namespace SternOtherGoldbachDag.Beyond6001SternCompositeGate


theorem beyond_6001_stern_gate_ok : SternOtherGoldbachDag.Specs.Beyond6001SternCompositeGateSpec := by
  intro _ firstShard secondShard tail n hn hodd hcomp h5777 h5993
  by_cases h₁ : n ≤ 3001
  · exact firstShard n hn h₁ hodd hcomp
  by_cases h₂ : n ≤ 6001
  · exact secondShard n (by omega) h₂ hodd hcomp h5777 h5993
  · exact tail n (by omega) hodd hcomp

end SternOtherGoldbachDag.Beyond6001SternCompositeGate

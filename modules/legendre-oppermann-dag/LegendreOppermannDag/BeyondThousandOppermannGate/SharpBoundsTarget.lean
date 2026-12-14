import LegendreOppermannDag.Specs

open scoped Classical

namespace LegendreOppermannDag.BeyondThousandOppermannGate


theorem beyond_thousand_oppermann_gate_ok : LegendreOppermannDag.Specs.BeyondThousandOppermannGateSpec := by

  intro _double first second frontier n hn
  by_cases h₁ : n ≤ 500
  · exact first n hn h₁
  by_cases h₂ : n ≤ 1000
  · exact second n (by omega) h₂
  · exact frontier n (by omega)


end LegendreOppermannDag.BeyondThousandOppermannGate

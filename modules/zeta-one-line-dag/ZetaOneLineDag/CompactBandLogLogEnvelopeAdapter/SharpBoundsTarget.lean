import ZetaOneLineDag.Specs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace ZetaOneLineDag.CompactBandLogLogEnvelopeAdapter

theorem compact_loglog_zeta_adapter_ok : ZetaOneLineDag.Specs.CompactBandLogLogEnvelopeAdapterSpec := by
  intro hfloor hcompact
  obtain ⟨B, hB, hbound⟩ := hcompact
  have hC : 0 < (5 / 4 : ℝ) * B := by positivity
  refine ⟨(5 / 4 : ℝ) * B, hC, ?_⟩
  intro t ht hthi
  calc
    _ ≤ B := hbound t ht hthi
    _ = ((5 / 4 : ℝ) * B) * (4 / 5) := by ring1
    _ ≤ _ := mul_le_mul_of_nonneg_left (hfloor t ht) hC.le

end ZetaOneLineDag.CompactBandLogLogEnvelopeAdapter

import Subcubic.RankinEndpointNumeric04

/-! The third window starts at the second window endpoint. -/
namespace Subcubic

theorem rankin_endpoint_05_sum : rankinCellSum (575646273/50000000) (90891527/3000000000) 60 ≤ ((17633666257/10000000000) : ℝ) :=
  rankin_endpoint_04_sum

theorem rankin_endpoint_05_bound {u : ℝ}
    (hu0 : Real.log 100000 ≤ u) (hlo : ((2666151/200000) : ℝ) ≤ u) (hhi : u ≤ ((3332689/250000) : ℝ)) :
    rankinExplicitLogBound (65528347/10000000) (39/10) u ≤ ((-63583/31250) : ℝ) :=
  rankin_endpoint_04_bound hu0 hlo hhi

end Subcubic

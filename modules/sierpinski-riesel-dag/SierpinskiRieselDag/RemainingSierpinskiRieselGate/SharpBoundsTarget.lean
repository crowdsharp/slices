import SierpinskiRieselDag.Specs

namespace SierpinskiRieselDag.RemainingSierpinskiRieselGate

theorem remaining_sierpinski_riesel_gate_ok : Specs.RemainingSierpinskiRieselGateSpec := by
  intro _ _ small plus minus
  constructor
  · intro k hk hbound
    rcases le_or_gt k 31 with h | h
    · exact (small k hk h).1
    · exact plus k hk h hbound
  · intro k hk hbound
    rcases le_or_gt k 31 with h | h
    · exact (small k hk h).2
    · exact minus k hk h hbound

end SierpinskiRieselDag.RemainingSierpinskiRieselGate

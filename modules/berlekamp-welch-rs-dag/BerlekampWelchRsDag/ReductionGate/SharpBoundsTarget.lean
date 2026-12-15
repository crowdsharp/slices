import BerlekampWelchRsDag.Specs

namespace BerlekampWelchRsDag.ReductionGate

theorem reduction_gate_ok : Specs.ReductionGateSpec := by
  intro agreement cap roots n k e x y P E Q hk hn hx hP _ hE hQ hd hpoints
  obtain ⟨G, hG, hvanish⟩ := agreement n k e x y P E Q hn hd hpoints
  have hcap := cap k e P E Q hk hP hE hQ
  exact sub_eq_zero.mp (roots n x G (Q - P * E) hx hvanish
    (hcap.imp_right fun h => h.trans_le hG))

end BerlekampWelchRsDag.ReductionGate

#print axioms BerlekampWelchRsDag.ReductionGate.reduction_gate_ok

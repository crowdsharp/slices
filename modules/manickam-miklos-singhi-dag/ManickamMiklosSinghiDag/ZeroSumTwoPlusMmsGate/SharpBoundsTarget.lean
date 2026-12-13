import ManickamMiklosSinghiDag.Specs

namespace ManickamMiklosSinghiDag.ZeroSumTwoPlusMmsGate

open ManickamMiklosSinghiDag.Specs

theorem zero_sum_two_plus_mms_gate_ok : ZeroSumTwoPlusMmsGateSpec := by
  intro singleton _ reduce zero n k x hk hnk hx
  by_cases h : k = 1
  · subst k
    exact singleton n x (by omega) hx
  · exact reduce zero n k x (by omega) hnk hx

#print axioms zero_sum_two_plus_mms_gate_ok

end ManickamMiklosSinghiDag.ZeroSumTwoPlusMmsGate

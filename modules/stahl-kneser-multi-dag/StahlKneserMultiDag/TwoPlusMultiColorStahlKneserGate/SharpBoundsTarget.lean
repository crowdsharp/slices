import StahlKneserMultiDag.Specs

namespace StahlKneserMultiDag.TwoPlusMultiColorStahlKneserGate

theorem k2_s2_stahl_kneser_gate_ok : Specs.TwoPlusMultiColorStahlKneserGateSpec := by
  intro oneColor singleton _ multi n k s m φ hk hnk hs hcard hdisj
  by_cases hk₁ : k = 1
  · subst k
    exact singleton n s m φ hnk hs hcard hdisj
  by_cases hs₁ : s = 1
  · subst s
    simpa using oneColor n k m φ hk hnk hcard hdisj
  exact multi n k s m φ (by omega) hnk (by omega) hcard hdisj

#print axioms k2_s2_stahl_kneser_gate_ok
end StahlKneserMultiDag.TwoPlusMultiColorStahlKneserGate

import ToeplitzInscribedSquareDag.Specs

open scoped Classical

namespace ToeplitzInscribedSquareDag.OriginAnchoredJordanToeplitzGate


theorem origin_anchored_toeplitz_gate_ok : ToeplitzInscribedSquareDag.Specs.OriginAnchoredJordanToeplitzGateSpec := by
  intro htranslate hanchored γ hc hp hi
  let δ (t : ℝ) := γ t - γ 0
  have hd : Continuous δ := hc.sub continuous_const
  have hzero (i : Fin 2) : δ 0 i = 0 := by simp [δ]
  have hperiod (t : ℝ) : δ (t+1) = δ t := by simp [δ, hp t]
  have hinj (s t : ℝ) (hs : 0 ≤ s) (hs' : s < 1) (ht : 0 ≤ t) (ht' : t < 1)
      (e : δ s = δ t) : s = t := by
    exact hi s t hs hs' ht ht' (sub_left_injective e)
  have h := htranslate δ 1 (γ 0) zero_lt_one (hanchored δ hd hzero hperiod hinj)
  have eqv : (fun (t : ℝ) (i : Fin 2) => 1 * δ t i + γ 0 i) = γ := by
    funext t i
    change 1 * (γ t i - γ 0 i) + γ 0 i = γ t i
    simp
  exact eqv ▸ h

end ToeplitzInscribedSquareDag.OriginAnchoredJordanToeplitzGate

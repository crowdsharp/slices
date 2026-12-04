import Pass70Prefix

namespace TwinBrunSieve.Certificate72

theorem combine_moment_bounds {s c s₀ s₁ c₀ c₁ a b : ℝ}
    (sLo : (451370836841058:ℝ)/10^15 ≤ s₀) (sHi : s₀ ≤ (451370852397159:ℝ)/10^15)
    (cLo : (4236907745739963:ℝ)/10^15 ≤ c₀) (cHi : c₀ ≤ (4236908067064093:ℝ)/10^15)
    (ds : s₁-s₀ ≤ (10312374415:ℝ)/10^15) (dc : c₁-c₀ ≤ (530492795469:ℝ)/10^15)
    (hs₀ : 2*a+b+s₀ ≤ s) (hc₀ : c ≤ -4*a^2-(3/2)*b^2-c₀)
    (hs₁ : s-(2*a+b+s₁) ≤ (592592:ℝ)/10^11)
    (hc₁ : -((380741:ℝ)/10^9) ≤ c-(-4*a^2-(3/2)*b^2-c₁))
    (al : (69314718045:ℝ)/10^11 ≤ a) (au : a ≤ (69314718070:ℝ)/10^11)
    (bl : (1098612288502:ℝ)/10^12 ≤ b) (bu : b ≤ (1098612289044:ℝ)/10^12) :
    (293627748/10^8:ℝ) ≤ s ∧ s ≤ 293629375/10^8 ∧
    -(797005481/10^8:ℝ) ≤ c ∧ c ≤ -(796914323/10^8) := by
  have a₀ : 0 ≤ a := le_trans (by norm_num) al
  have b₀ : 0 ≤ b := le_trans (by norm_num) bl
  have aL := pow_le_pow_left₀ (by norm_num) al 2
  have aU := pow_le_pow_left₀ a₀ au 2
  have bL := pow_le_pow_left₀ (by norm_num) bl 2
  have bU := pow_le_pow_left₀ b₀ bu 2
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [sLo,hs₀,al,bl]
  · linarith only [sHi,ds,hs₁,au,bu]
  · linarith only [cHi,dc,hc₁,aU,bU]
  · linarith only [cLo,hc₀,aL,bL]

end TwinBrunSieve.Certificate72


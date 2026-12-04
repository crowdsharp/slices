import Pass72Eta
import Pass72Coefficients

namespace TwinBrunSieve.Certificate72
noncomputable abbrev laurentConstantAt (t : ℝ) :=
  kernelMoment 2/2-2*Real.eulerMascheroniConstant*kernelMoment 1+
    (Real.eulerMascheroniConstant^2-2*t)*kernelMoment 0

theorem constant_from_stieltjes_bounds {t : ℝ} (tl : -(728159/10^7:ℝ) ≤ t) (tu : t ≤ -(728158/10^7:ℝ)) :
    (52946280/10^8:ℝ) ≤ laurentConstantAt t ∧ laurentConstantAt t ≤ 52952938/10^8 := by
  let g := Real.eulerMascheroniConstant
  let v := manuscriptS1+2*g
  have hr := laurent_constant_coefficient_ratio g t
  change laurentConstantAt t/(kernelMoment 0/2) = v^2+manuscriptS2-2*g^2-4*t at hr
  have H := (div_eq_iff laurent_leading_coefficient_pos.ne').mp hr
  obtain ⟨gl,gu⟩ := euler_gamma_enclosure
  obtain ⟨sl,su,cl,cu⟩ := prime_moment_enclosures
  obtain ⟨al,au⟩ := leading_coefficient_enclosure
  have vl : (818141755/200000000:ℝ) ≤ v := by dsimp [v,g]; linarith only [sl,gl]
  have vu : v ≤ 818145023/200000000 := by dsimp [v,g]; linarith only [su,gu]
  have v2l := pow_le_pow_left₀ (by norm_num) vl 2
  have v2u := pow_le_pow_left₀ (le_trans (by norm_num) vl) vu 2
  have g2l := pow_le_pow_left₀ (by norm_num) gl.le 2
  have g2u := pow_le_pow_left₀ (le_trans (by norm_num) gl.le) gu.le 2
  change _ ≤ g^2 at g2l
  change g^2 ≤ _ at g2u
  let lo : ℝ := (818141755/200000000:ℝ)^2-797005481/10^8-2*(57721568/10^8)^2+4*(728158/10^7)
  let hi : ℝ := (818145023/200000000:ℝ)^2-796914323/10^8-2*(57721565/10^8)^2+4*(728159/10^7)
  have hl : lo ≤ v^2+manuscriptS2-2*g^2-4*t := by dsimp [lo]; linarith only [v2l,cl,g2u,tu]
  have hu : v^2+manuscriptS2-2*g^2-4*t ≤ hi := by dsimp [hi]; linarith only [v2u,cu,g2l,tl]
  rw [H]
  constructor
  · exact (by norm_num [lo] : (52946280/10^8:ℝ) ≤ lo*(6311581179/10^11)).trans
      (mul_le_mul hl al (by norm_num) (le_trans (by norm_num [lo]) hl))
  · exact (mul_le_mul hu au laurent_leading_coefficient_pos.le (by norm_num [hi])).trans
      (by norm_num [hi] : hi*(6311587568/10^11:ℝ) ≤ 52952938/10^8)

end TwinBrunSieve.Certificate72



import Pass90CurvatureReplay
import Pass90CurvatureTailSum
import Pass90Prop32
import Pass74Laurent

namespace TwinBrunSieve.Certificate90Curve
open Certificate72 Certificate74 Certificate76 BrunTitchmarsh

theorem curvature_from_replay
    (rows : Ranges 179999 6400001 560801539314 560801977968) :
    -(7969768:ℝ)/10^6 ≤ manuscriptS2 ∧ manuscriptS2 ≤ -(7969703:ℝ)/10^6 := by
  have hi := ranges_sound rows (by decide) (by decide)
  have hc := log_head_bounds.cLo
  have hd := log_head_bounds.cHi
  change (4236907745739963:ℝ)/10^15 ≤ value 179999 at hc
  change value 179999 ≤ (4236908067064093:ℝ)/10^15 at hd
  have h := abs_le.mp Real.log_two_near_10
  have l2 : (69314718045/10^11:ℝ) ≤ Real.log 2 := by linarith only [h.1]
  have u2 : Real.log 2 ≤ (69314718070/10^11:ℝ) := by linarith only [h.2]
  obtain ⟨l3,u3⟩ := log_three_bounds
  have h2 := pow_le_pow_left₀ (by norm_num) l2 2
  have t2 := pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) u2 2
  have h3 := pow_le_pow_left₀ (by norm_num) l3 2
  have t3 := pow_le_pow_left₀ (Real.log_nonneg (by norm_num)) u3 2
  have e : manuscriptS2Partial 6400001 = -4*(Real.log 2)^2-(3/2)*(Real.log 3)^2-value 6400001 :=
    curve_partial _
  have finish := (abs_le.mp final_tail_loss).1
  have cmax := manuscriptS2_le_partial 6400001
  constructor <;> linarith only [hi.1,hi.2,hc,hd,e,finish,cmax,finite_tail_loss,h2,t2,h3,t3]

theorem constant_coefficient_from_curvature
    (cc : -(7969768:ℝ)/10^6 ≤ manuscriptS2 ∧ manuscriptS2 ≤ -(7969703:ℝ)/10^6) :
    (52948607:ℝ)/10^8 ≤ actualSieveA0 ∧ actualSieveA0 ≤ (52949258:ℝ)/10^8 := by
  let g := Real.eulerMascheroniConstant
  let v := manuscriptS1+2*g
  let t := firstStieltjesConstant
  have hr := laurent_constant_coefficient_ratio g t
  change Certificate72.constantCoefficient/(kernelMoment 0/2) = v^2+manuscriptS2-2*g^2-4*t at hr
  have H := (div_eq_iff laurent_leading_coefficient_pos.ne').mp hr
  have vl := Certificate73.eta_ratio_enclosure.1
  have vu := eta_ratio_upper
  rw [Certificate72.etaRatio,laurent_linear_coefficient_ratio] at vl vu
  have lv : (81814394783:ℝ)/(2*10^10) ≤ v := by dsimp [v,g]; linarith only [vl]
  have uv : v ≤ (8181440847:ℝ)/(2*10^9) := by dsimp [v,g]; linarith only [vu]
  obtain ⟨gl,gu⟩ := euler_gamma_bounds47
  have v2l := pow_le_pow_left₀ (by norm_num) lv 2
  have v2u := pow_le_pow_left₀ (le_trans (by norm_num) lv) uv 2
  have g2l := pow_le_pow_left₀ (by norm_num) gl.le 2
  have g2u := pow_le_pow_left₀ (le_trans (by norm_num) gl.le) gu.le 2
  change _ ≤ g^2 at g2l
  change g^2 ≤ _ at g2u
  obtain ⟨cl,cu⟩ := cc
  obtain ⟨tl,tu⟩ := firstStieltjesConstant_numeric
  change _ ≤ t at tl
  change t ≤ _ at tu
  have lo : (83891270:ℝ)/10^7 ≤ v^2+manuscriptS2-2*g^2-4*t := by
    linarith only [v2l,cl,g2u,tu]
  have hi : v^2+manuscriptS2-2*g^2-4*t ≤ (83891990:ℝ)/10^7 := by
    linarith only [v2u,cu,g2l,tl]
  change _ ≤ Certificate72.constantCoefficient ∧ Certificate72.constantCoefficient ≤ _
  rw [H]
  obtain ⟨al,au⟩ := Certificate90.manuscript_quadratic_coefficient
  change (6311583:ℝ)/10^8 < kernelMoment 0/2 at al
  change kernelMoment 0/2 < (6311585:ℝ)/10^8 at au
  constructor
  · exact (by norm_num : (52948607:ℝ)/10^8 ≤ (83891270/10^7)*(6311583/10^8)).trans
      (mul_le_mul lo al.le (by norm_num) (le_trans (by norm_num) lo))
  · exact (mul_le_mul hi au.le laurent_leading_coefficient_pos.le (by norm_num)).trans
      (by norm_num : (83891990/10^7:ℝ)*(6311585/10^8) ≤ 52949258/10^8)
end TwinBrunSieve.Certificate90Curve

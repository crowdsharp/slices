import TwinJacobsthal.Pass167RelativeDensity
import TwinJacobsthal.Pass167Moments

namespace TwinJacobsthal.Pass167
open Pass126 Pass127 Pass100Replay
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 5500000

def PrimeLogRange (width : ℝ) : Prop :=
  ∃ a b : ℝ, b-a ≤ width ∧ ∀ N : ℕ, Real.exp 812 ≤ (N:ℝ) →
    a ≤ primeLogError N ∧ primeLogError N ≤ b

def NarrowPrimeLogRange : Prop := PrimeLogRange (57/200)

private theorem known_prime_log_range : PrimeLogRange (6657/10000) := by
  have he := Real.sum_le_exp_of_nonneg (x:=(100:ℝ)) (by norm_num) 12
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  refine ⟨-(16337/10000),-(968/1000),by norm_num,?_⟩
  intro N hN
  have hlarge : 100000000000000 ≤ N := by
    have h := Real.exp_le_exp.mpr (show (100:ℝ) ≤ 812 by norm_num)
    exact_mod_cast (show (100000000000000:ℝ) ≤ (N:ℝ) by linarith only [he,h,hN])
  unfold primeLogError primeLogPartial
  constructor <;> linarith only [Pass109.prime_log_mass_lower hlarge,
    Pass105.prime_log_mass_upper_fractional (show 4000000 ≤ N by omega)]

private theorem exp_linear_upper {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/1250) :
    Real.exp e ≤ 1+(1250/1249:ℝ)*e := by
  have hpos : 0 < 1-e := by linarith
  have hdiv := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1249/1250)
    (show (1249/1250:ℝ) ≤ 1-e by linarith)
  refine (Real.exp_bound_div_one_sub_of_interval he (by linarith)).trans ?_
  rw [show 1/(1-e) = 1+e*(1/(1-e)) by field_simp [hpos.ne']]
  exact add_le_add_left (by
    simpa only [mul_comm e, show (1:ℝ)/(1249/1250)=1250/1249 by norm_num]
      using mul_le_mul_of_nonneg_left hdiv he) _

private theorem density_curve_of_range {z L width : ℝ} (hz : 1 < z) (hlog : L ≤ Real.log z)
    (hL : 6000 ≤ L) (hw : 0 ≤ width) (hRange : PrimeLogRange width)
    (hbudget : 2*(width+1/10^14)/(L-8) ≤ 9516/10^8)
    {i j : ℕ} (hi : 4374 ≤ i) (hij : i ≤ j) (hjb : j ≤ 32256) :
    sieveV (meshCut z i j)/sieveV z ≤ (edgeMoment i j:ℝ)/edgeDenominator i := by
  have hz₀ : 0 < z := by linarith
  have hi₀ : 0 < (i:ℝ) := by exact_mod_cast (show 0 < i by omega)
  have hj₀ : 0 < (j:ℝ) := by exact_mod_cast (show 0 < j by omega)
  let r : ℝ := (j:ℝ)/i
  let t : ℝ := L*(i:ℝ)/j
  let x := meshCut z i j
  have hr₀ : 0 < r := div_pos hj₀ hi₀
  have hr₈ : r ≤ 8 := (div_le_iff₀ hi₀).mpr (by exact_mod_cast (show j ≤ 8*i by omega))
  have ht : 813 ≤ t := by
    have h := mul_le_mul_of_nonneg_right hL hi₀.le
    apply (le_div_iff₀ hj₀).mpr
    have hb : (813:ℝ)*(j:ℝ) ≤ 6000*(i:ℝ) := by exact_mod_cast (show 813*j ≤ 6000*i by omega)
    linarith only [h,hb]
  have hx₀ : 0 < x := meshCut_pos hz₀ _ _
  have hxz : x ≤ z := by
    unfold x meshCut
    exact (Real.rpow_le_rpow_of_exponent_le hz.le
      ((div_le_one hj₀).mpr (by exact_mod_cast hij))).trans_eq (Real.rpow_one z)
  have hlogX : Real.log x = (i:ℝ)*Real.log z/j := by
    dsimp only [x]
    rw [meshCut,Real.log_rpow hz₀,div_mul_eq_mul_div]
  have htx : t ≤ Real.log x := by
    rw [hlogX]
    simpa only [mul_comm (Real.log z) (i:ℝ)] using
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlog hi₀.le) hj₀.le
  have hexp := (Real.le_log_iff_exp_le hx₀).mp htx
  have hs := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1:ℝ)) (Real.exp_pos (t-1)).le
  rw [← Real.exp_add,sub_add_cancel] at hs
  have hcut : Real.exp (t-1)+1 ≤ x := by
    linarith only [hexp,hs,Real.one_le_exp (by linarith : 0 ≤ t-1)]
  have hbig : 10^14+2 ≤ x := by
    have h := Real.sum_le_exp_of_nonneg (x:=(100:ℝ)) (by norm_num) 12
    norm_num [Finset.sum_range_succ,Nat.factorial] at h ⊢
    linarith only [h, hcut, Real.exp_le_exp.mpr (show 100 ≤ t-1 by linarith)]
  have hLogX : t-1 ≤ Real.log (x-1) := by
    simpa using Real.log_le_log (Real.exp_pos (t-1)) (show Real.exp (t-1) ≤ x-1 by linarith)
  have hsmall : 1/(x-2) ≤ (1/10^14:ℝ) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [hbig])
  have hsmall' : 1/(x-1) ≤ (1/10^14:ℝ) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith only [hbig])
  obtain ⟨a,b,hab,hE⟩ := hRange
  have hdiff := reciprocal_error_difference (by linarith only [hbig] : 3 ≤ x) hxz (a:=a) (b:=b)
    (fun N hN => hE N ((Real.exp_le_exp.mpr (show 812 ≤ t-1 by linarith)).trans (by linarith)))
  have hdiff' := hdiff.trans
    ((div_le_div_of_nonneg_right (add_le_add hab hsmall') (by linarith : 0 ≤ Real.log (x-1))).trans
      (div_le_div_of_nonneg_left (by linarith : 0 ≤ width+1/10^14) (by linarith) hLogX))
  have hrt : r*(t-1)=L-r := by unfold r t; field_simp [hi₀.ne',hj₀.ne']; ring
  have hcoeff : 2*((width+1/10^14)/(t-1)) ≤ (9516/10^8:ℝ)*r := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ (by linarith : 0 < t-1)).mpr
    rw [mul_assoc,hrt]
    exact ((div_le_iff₀ (by linarith : 0 < L-8)).mp hbudget).trans
      (mul_le_mul_of_nonneg_left (by linarith : L-8 ≤ L-r) (by norm_num))
  let d : ℝ := (9516/(2*10^8):ℝ)*r+1/10^14
  have hd : primeReciprocalError z-primeReciprocalError x+1/(x-1) ≤ d := by
    unfold d
    linarith only [hdiff',hcoeff,hsmall']
  have he : 0 ≤ 2*d := by unfold d; linarith only [hr₀]
  have he' : 2*d ≤ 1/1250 := by unfold d; linarith only [hr₈]
  have hK : Real.exp (2*d)*(1+1/(x-2)) ≤ (1000000000001:ℝ)/10^12+(9524/10^8:ℝ)*r := by
    have hx2 : 0 < x-2 := by linarith only [hbig]
    calc
      _ ≤ (1+(1250/1249:ℝ)*(2*d))*(1+1/10^14) :=
        mul_le_mul (exp_linear_upper he he') (add_le_add_left hsmall 1)
          (by have := one_div_nonneg.mpr hx2.le; linarith) (add_nonneg (by norm_num) (mul_nonneg (by norm_num) he))
      _ ≤ _ := by unfold d; linarith only [hr₀.le]
  have hscale : Real.log z/Real.log x=r := by
    rw [hlogX]
    unfold r
    field_simp [hi₀.ne',hj₀.ne',(Real.log_pos hz).ne']; ring
  have hu := normalized_density_ratio_of_difference (by linarith only [hbig]) (by linarith only [hbig,hxz]) hd hK
  rw [hscale] at hu
  refine hu.trans_eq ?_
  unfold r edgeMoment edgeDenominator
  push_cast
  field_simp [hi₀.ne']; ring

theorem density_curve {z : ℝ} (hz : 1 < z) (hlog : 6000 ≤ Real.log z)
    (hguard : 14000 ≤ Real.log z ∨ NarrowPrimeLogRange)
    {i j : ℕ} (hi : 4374 ≤ i) (hij : i ≤ j) (hjb : j ≤ 32256) :
    sieveV (meshCut z i j)/sieveV z ≤ (edgeMoment i j:ℝ)/edgeDenominator i := by
  rcases hguard with h | h
  · exact density_curve_of_range hz h (by norm_num) (by norm_num) known_prime_log_range
      (by norm_num) hi hij hjb
  · exact density_curve_of_range hz hlog (by norm_num) (by norm_num) h (by norm_num) hi hij hjb

end
end TwinJacobsthal.Pass167

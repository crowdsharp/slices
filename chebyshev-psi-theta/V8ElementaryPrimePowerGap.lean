import V8PrimeGapCells0
import V8PrimeGapCells1
import V8PrimeGapCells2
import V8PrimeGapCells3
import Mathlib.Analysis.Complex.ExponentialBounds

/-! The original V8 export and its large-endpoint estimate. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace JacobsthalFormal.V8Transfer.PrimeGap
open V5Transfer.PrimeGap
open scoped BigOperators
noncomputable section

def powerCut (n k : ℕ) : ℝ :=
  ∑ p ∈ ((Finset.range (Nat.sqrt n+1)).filter Nat.Prime).filter (fun p=>k≤Nat.log p n),Real.log (p:ℝ)

theorem theta_linear_log_four {u : ℝ} (hu : 0≤u) : primeThetaSummatory u≤u*Real.log 4 := by
  have h := primeThetaNat_le ⌊u⌋₊
  exact h.trans (mul_le_mul_of_nonneg_right (Nat.floor_le hu) (Real.log_nonneg (by norm_num)))

theorem powerCut_root_upper {n k : ℕ} (hn : 1≤n) (hk : 0<k) {x : ℝ}
    (hnx : (n:ℝ)≤x) : powerCut n k≤primeThetaSummatory (x^((k:ℝ)⁻¹)) := by
  have hx : 0<x := by
    have hnr : (1:ℝ)≤n := by exact_mod_cast hn
    linarith
  unfold powerCut primeThetaSummatory
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hp,hklog⟩ := Finset.mem_filter.mp hp
    obtain ⟨_,hprime⟩ := Finset.mem_filter.mp hp
    have hpow : p^k≤n := Nat.pow_le_of_le_log (by omega) hklog
    have hpowR : (p:ℝ)^k≤x := (show (p:ℝ)^k≤(n:ℝ) by exact_mod_cast hpow).trans hnx
    have hr := Real.rpow_le_rpow (by positivity : (0:ℝ)≤(p:ℝ)^k) hpowR
      (by positivity : (0:ℝ)≤(k:ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (Nat.cast_nonneg p) (by omega : k≠0)] at hr
    have hf : p≤⌊x^((k:ℝ)⁻¹)⌋₊ := (Nat.le_floor_iff (Real.rpow_nonneg hx.le _)).mpr hr
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hprime⟩
  · intro p hp _
    have hprime := (Finset.mem_filter.mp hp).2
    exact Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)

theorem gap_le_powerCuts {x : ℝ} (hx : 1≤x) :
    mangoldtSummatory x-primeThetaSummatory x≤
      powerCut ⌊x⌋₊ 2+powerCut ⌊x⌋₊ 3+powerCut ⌊x⌋₊ 4+
        (Real.log x/Real.log 2)*powerCut ⌊x⌋₊ 5 := by
  have hx0 : 0≤x := by linarith
  have hn : 1≤⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr (by simpa using hx)
  have hl2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hln : Real.log (⌊x⌋₊:ℝ)≤Real.log x := Real.log_le_log
    (by exact_mod_cast (show 0<⌊x⌋₊ by omega)) (Nat.floor_le hx0)
  rw [mangoldtSummatory_eq_primePowerPsi,primeThetaSummatory_eq_primePowerTheta,PrimePowerSeparation.psi_sub_theta]
  have hterm (p : ℕ) (hp : p∈(Finset.range (Nat.sqrt ⌊x⌋₊+1)).filter Nat.Prime) :
      ((Nat.log p ⌊x⌋₊-1:ℕ):ℝ)*Real.log (p:ℝ)≤
      (if 2≤Nat.log p ⌊x⌋₊ then Real.log (p:ℝ) else 0)+
      (if 3≤Nat.log p ⌊x⌋₊ then Real.log (p:ℝ) else 0)+
      (if 4≤Nat.log p ⌊x⌋₊ then Real.log (p:ℝ) else 0)+
      (Real.log x/Real.log 2)*(if 5≤Nat.log p ⌊x⌋₊ then Real.log (p:ℝ) else 0) := by
    have hp' := (Finset.mem_filter.mp hp).2
    have hlp : 0≤Real.log (p:ℝ) := Real.log_nonneg (by exact_mod_cast hp'.one_lt.le)
    have h2p : Real.log 2≤Real.log (p:ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hp'.two_le)
    have hm := PrimePowerSeparation.prime_log_multiplicity_le hn hp'
    have hkm : (Nat.log p ⌊x⌋₊:ℝ)≤Real.log x/Real.log 2 := by
      apply (le_div_iff₀ hl2).mpr
      exact (mul_le_mul_of_nonneg_left h2p (Nat.cast_nonneg _)).trans (hm.trans hln)
    have hnat (k : ℕ) : k-1≤(if 2≤k then 1 else 0)+(if 3≤k then 1 else 0)+
        (if 4≤k then 1 else 0)+(if 5≤k then k else 0) := by split_ifs <;> omega
    have hr : ((Nat.log p ⌊x⌋₊-1:ℕ):ℝ)≤
        (if 2≤Nat.log p ⌊x⌋₊ then 1 else 0)+(if 3≤Nat.log p ⌊x⌋₊ then 1 else 0)+
        (if 4≤Nat.log p ⌊x⌋₊ then 1 else 0)+(if 5≤Nat.log p ⌊x⌋₊ then (Nat.log p ⌊x⌋₊:ℝ) else 0) := by
      exact_mod_cast hnat (Nat.log p ⌊x⌋₊)
    have he : (if 5≤Nat.log p ⌊x⌋₊ then (Nat.log p ⌊x⌋₊:ℝ) else 0)≤
        (if 5≤Nat.log p ⌊x⌋₊ then Real.log x/Real.log 2 else 0) := by split_ifs <;> first | exact hkm | exact le_rfl
    have h := mul_le_mul_of_nonneg_right (hr.trans (add_le_add le_rfl he)) hlp
    simpa only [add_mul,ite_mul,one_mul,zero_mul,mul_ite,mul_zero] using h
  have hs := Finset.sum_le_sum hterm
  simpa only [powerCut,Finset.sum_filter,Finset.sum_add_distrib,Finset.mul_sum,mul_ite,mul_zero] using hs

theorem gap_root_bound {x : ℝ} (hx : 1≤x) :
    mangoldtSummatory x-primeThetaSummatory x≤primeThetaSummatory (Real.sqrt x)+
      Real.log 4*(x^((3:ℝ)⁻¹)+x^((4:ℝ)⁻¹)+(Real.log x/Real.log 2)*x^((5:ℝ)⁻¹)) := by
  have hx0 : 0≤x := by linarith
  have hn : 1≤⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr (by simpa using hx)
  have h2 := powerCut_root_upper hn (by decide : 0<2) (Nat.floor_le hx0)
  have h3 := (powerCut_root_upper hn (by decide : 0<3) (Nat.floor_le hx0)).trans
    (theta_linear_log_four (Real.rpow_nonneg hx0 _))
  have h4 := (powerCut_root_upper hn (by decide : 0<4) (Nat.floor_le hx0)).trans
    (theta_linear_log_four (Real.rpow_nonneg hx0 _))
  have h5 := (powerCut_root_upper hn (by decide : 0<5) (Nat.floor_le hx0)).trans
    (theta_linear_log_four (Real.rpow_nonneg hx0 _))
  have hc : 0≤Real.log x/Real.log 2 := div_nonneg (Real.log_nonneg hx) (Real.log_nonneg (by norm_num))
  have h5' := mul_le_mul_of_nonneg_left h5 hc
  have he : x^((2:ℝ)⁻¹)=Real.sqrt x := by rw [Real.sqrt_eq_rpow];norm_num
  simp only [Nat.cast_ofNat] at h2 h3 h4 h5'
  rw [he] at h2
  have h := gap_le_powerCuts hx
  nlinarith only [h,h2,h3,h4,h5']

theorem linear_exp_tail {w w₀ a : ℝ} (hw₀ : 0≤w₀) (hw : w₀≤w) (ha : 1≤a*w₀) :
    w*Real.exp (-a*w)≤w₀*Real.exp (-a*w₀) := by
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a*(w-w₀))) hw₀
  have hh := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hw)
  have h : w≤w₀*Real.exp (a*(w-w₀)) := by nlinarith only [he,hh]
  calc
    _ ≤ (w₀*Real.exp (a*(w-w₀)))*Real.exp (-a*w) :=
      mul_le_mul_of_nonneg_right h (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc,←Real.exp_add];congr 1;ring

theorem elementary_fifth_anchor :
    Real.exp (-(36/5:ℝ)*Real.log 2)<1/146 := by
  have hb : (146:ℝ)<Real.exp ((36/5:ℝ)*Real.log 2) := by
    by_contra h
    have hp := pow_le_pow_left₀ (Real.exp_pos ((36/5:ℝ)*Real.log 2)).le
      (le_of_not_gt h) 5
    rw [←Real.exp_nat_mul] at hp
    norm_num only [Nat.cast_ofNat] at hp
    rw [show (5:ℝ)*((36/5)*Real.log 2)=Real.log ((2:ℝ)^36) by rw [Real.log_pow];norm_num;ring,
      Real.exp_log (by norm_num : (0:ℝ)<2^36)] at hp
    norm_num at hp
  have hi := one_div_lt_one_div_of_lt (by norm_num : (0:ℝ)<146) hb
  rw [show -(36/5:ℝ)*Real.log 2=-((36/5)*Real.log 2) by ring,Real.exp_neg]
  simpa only [one_div] using hi

theorem gap_large_elementary {x : ℝ} (hx : (4096:ℝ)^2<x) :
    mangoldtSummatory x-primeThetaSummatory x<2*Real.sqrt x := by
  have hx0 : 0<x := by linarith
  let z := Real.sqrt x
  let w := Real.log z
  let w₀ : ℝ := 12*Real.log 2
  have hz : 4096<z := (Real.lt_sqrt (by norm_num)).mpr hx
  have hz0 : 0<z := by linarith
  have hw : w₀≤w := by
    have h := Real.log_le_log (by norm_num : (0:ℝ)<4096) hz.le
    rw [show (4096:ℝ)=2^12 by norm_num,Real.log_pow] at h
    exact h
  have hl2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have hw₀ : 8≤w₀ := by dsimp [w₀];linarith [Real.log_two_gt_d9]
  have hxe : Real.log x=2*w := by dsimp [w,z];rw [Real.log_sqrt hx0.le];ring
  have hze : z=Real.exp w := (Real.exp_log hz0).symm
  have hroot (k : ℝ) : x^(k⁻¹)=z*Real.exp ((2*k⁻¹-1)*w) := by
    rw [Real.rpow_def_of_pos hx0,hxe,hze,←Real.exp_add];congr 1;ring
  have h3 : x^((3:ℝ)⁻¹)=z*Real.exp (-w/3) := by rw [hroot];congr 2 <;> ring
  have h4 : x^((4:ℝ)⁻¹)=z*Real.exp (-w/2) := by rw [hroot];congr 2 <;> ring
  have h5 : x^((5:ℝ)⁻¹)=z*Real.exp (-(3/5)*w) := by rw [hroot];congr 2 <;> ring
  have he3 : Real.exp (-w/3)≤1/16 := by
    calc
      _ ≤ Real.exp (-w₀/3) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by
        dsimp [w₀]
        rw [show -(12*Real.log 2)/3=-(Real.log ((2:ℝ)^4)) by rw [Real.log_pow];norm_num;ring,
          Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2^4)]
        norm_num
  have he4 : Real.exp (-w/2)≤1/64 := by
    calc
      _ ≤ Real.exp (-w₀/2) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by
        dsimp [w₀]
        rw [show -(12*Real.log 2)/2=-(Real.log ((2:ℝ)^6)) by rw [Real.log_pow];norm_num;ring,
          Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<2^6)]
        norm_num
  have het : (2*w/Real.log 2)*Real.exp (-(3/5)*w)≤24/146 := by
    have h := linear_exp_tail (a:=3/5) (by linarith : 0≤w₀) hw (by linarith)
    have hp := mul_le_mul_of_nonneg_left h (show 0≤2/Real.log 2 by positivity)
    have he₀ : Real.exp (-(3/5)*w₀)≤1/146 := by
      convert elementary_fifth_anchor.le using 1 <;> dsimp [w₀] <;> congr 1 <;> ring
    have h₀ : (2/Real.log 2)*(w₀*Real.exp (-(3/5)*w₀))≤24/146 := by
      calc
        _ = 24*Real.exp (-(3/5)*w₀) := by dsimp [w₀];field_simp;ring
        _ ≤ _ := by linarith only [he₀]
    convert hp.trans h₀ using 1 <;> ring
  have hlog4 : Real.log (4:ℝ)≤7/5 := by
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith [Real.log_two_lt_d9]
  have htheta := theta_linear_log_four hz0.le
  have hgap := gap_root_bound (show 1≤x by linarith)
  rw [h3,h4,h5,hxe] at hgap
  have ht : Real.exp (-w/3)+Real.exp (-w/2)+(2*w/Real.log 2)*Real.exp (-(3/5)*w)
      ≤1/16+1/64+24/146 := by linarith only [he3,he4,het]
  have htail := mul_le_mul_of_nonneg_left ht hz0.le
  have hlog4n : 0≤Real.log (4:ℝ) := Real.log_nonneg (by norm_num)
  have htail' := mul_le_mul_of_nonneg_left htail hlog4n
  have hsum : mangoldtSummatory x-primeThetaSummatory x≤
      Real.log 4*z*(1+1/16+1/64+24/146) := by
    nlinarith only [hgap,htheta,htail']
  apply hsum.trans_lt
  have hm := mul_le_mul_of_nonneg_right hlog4
    (show 0≤z*(1+1/16+1/64+24/146) by positivity)
  have hnum : (7/5:ℝ)*(1+1/16+1/64+24/146)<2 := by norm_num
  nlinarith only [hm,mul_lt_mul_of_pos_right hnum hz0]

theorem finite_gap {x : ℝ} (hx : 0<x) (hmax : x≤16777216) :
    0≤mangoldtSummatory x-primeThetaSummatory x ∧
      mangoldtSummatory x-primeThetaSummatory x<2*Real.sqrt x := by
  refine ⟨mangoldt_primeTheta_gap_nonneg x,?_⟩
  by_cases hsmall : x<4
  · rw [mangoldt_primeTheta_gap_zero_below_four hsmall]
    positivity
  have h4 : 4≤⌊x⌋₊ := (Nat.le_floor_iff hx.le).mpr (by simpa using le_of_not_gt hsmall)
  have hn : ⌊x⌋₊≤16777216 := Nat.floor_le_of_le (show x≤((16777216:ℕ):ℝ) by simpa using hmax)
  by_cases h0 : ⌊x⌋₊<389017
  · apply gap_lt_two_sqrt_of_cells validLogs logRows_nodup logRows_cover checkedCells_0 hx.le (by omega) _ hn
    rw [endCells_0]
    omega
  by_cases h1 : ⌊x⌋₊<2679769
  · apply gap_lt_two_sqrt_of_cells validLogs logRows_nodup logRows_cover checkedCells_1 hx.le (by omega) _ hn
    rw [endCells_1]
    omega
  by_cases h2 : ⌊x⌋₊<7880599
  · apply gap_lt_two_sqrt_of_cells validLogs logRows_nodup logRows_cover checkedCells_2 hx.le (by omega) _ hn
    rw [endCells_2]
    omega
  apply gap_lt_two_sqrt_of_cells validLogs logRows_nodup logRows_cover checkedCells_3 hx.le (by omega) _ hn
  rw [endCells_3]
  omega
end
end JacobsthalFormal.V8Transfer.PrimeGap

namespace JacobsthalFormal.V8Transfer
theorem prime_power_gap {x : ℝ} (hx : 0<x) :
    0≤mangoldtSummatory x-primeThetaSummatory x ∧
      mangoldtSummatory x-primeThetaSummatory x<2*Real.sqrt x := by
  by_cases h : x≤(4096:ℝ)^2
  · exact PrimeGap.finite_gap hx (by norm_num at h;exact h)
  · exact ⟨mangoldt_primeTheta_gap_nonneg x,PrimeGap.gap_large_elementary (lt_of_not_ge h)⟩
end JacobsthalFormal.V8Transfer

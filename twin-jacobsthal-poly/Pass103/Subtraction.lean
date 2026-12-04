import Subcubic.Wheel210JSharp
import Subcubic.Wheel210UpsilonSharp
import Subcubic.Wheel210DenominatorUpper
import Pass102.Scales

namespace Subcubic.Pass103
open Wheel210 Oppermann Finset
open scoped BigOperators

theorem log50000 : Real.log 50000 ≤ 11 := by
  have h := Real.log_le_log (by norm_num : (0:ℝ)<50000) (by norm_num : (50000:ℝ)≤ 5*10^4)
  rw [Real.log_mul (by norm_num) (by norm_num),Real.log_pow] at h
  have h5 : Real.log 5 = Real.log 10-Real.log 2 := by rw [← Real.log_div (by norm_num) (by norm_num)]; norm_num
  rw [h5] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith only [h,rankin_log_ten_bounds.2,Window2.log_two_bounds.1]

theorem cofactor_upper {Y : ℝ} (hY : 1≤Y) :
    (35/8:ℝ)*fullSelbergDenominator Y ≤ Real.log Y+5 := by
  by_cases hh : 50000≤Y
  · linarith only [fullSelbergDenominator_upper_273_from_50000 hh]
  have h := fullSelbergDenominator_upper hY
  have hl := (Real.log_le_log (by linarith : 0<Y) (le_of_not_ge hh)).trans log50000
  linarith only [h,hl]

theorem tail_reciprocal {Z z ε : ℝ}
    (hm : PartialMertensInput 100000 ε) (he : 0≤ε)
    (hz : 100000≤z) (hzZ : z≤Z) :
    (∑ p ∈ (largePrimes Z z).filter (fun p : ℕ => Z/100000 < (p:ℝ)), 1/(p:ℝ)) ≤
      12/Real.log z+ε := by
  classical
  let a := max z (Z/100000)
  have hza : z≤a := le_max_left ..
  have ha : 1<a := by linarith
  have haZ : a≤Z := max_le hzZ (by linarith)
  have hsub : (largePrimes Z z).filter (fun p : ℕ => Z/100000 < (p:ℝ)) ⊆ largePrimes Z a := by
    intro p hp
    obtain ⟨hm,ht⟩ := Finset.mem_filter.mp hp
    obtain ⟨hpp,hpz,hpZ⟩ := (mem_largePrimes (by linarith : 0≤Z)).mp hm
    exact (mem_largePrimes (by linarith : 0≤Z)).mpr ⟨hpp,max_le hpz ht.le,hpZ⟩
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := fun p : ℕ => 1/(p:ℝ)) (by intros; positivity)
  have hp := mertens_reciprocal_prime_closed hm he (hz.trans hza) haZ
  have hlog : Real.log Z-Real.log a ≤ 12 := by
    have hquot : Z/a ≤ 100000 := (div_le_iff₀ (by linarith : 0<a)).mpr
      (by have := le_max_right z (Z/100000); dsimp [a]; linarith)
    have h := (Real.log_le_log (div_pos (by linarith : 0<Z) (by linarith : 0<a)) hquot).trans (show Real.log (100000:ℝ)≤12 by
      rw [show (100000:ℝ)=10^5 by norm_num,Real.log_pow]; norm_num only [Nat.cast_ofNat]; linarith only [rankin_log_ten_bounds.2])
    rwa [Real.log_div (by linarith : Z≠0) (by linarith : a≠0)] at h
  have hpos := Real.log_pos (show 1<z by linarith)
  exact hs.trans (hp.trans (add_le_add_right ((loglog_difference_le ha haZ).trans
    ((div_le_div_of_nonneg_right hlog (Real.log_pos ha).le).trans
      (div_le_div_of_nonneg_left (by norm_num) hpos (Real.log_le_log (by linarith) hza)))) _))

theorem subtraction_at_envelope {W Z z ε B c : ℝ}
    (hm : PartialMertensInput 100000 ε) (he : 0≤ε) (hz : 100000≤z)
    (hc : 1/2≤c) (hc1 : c≤1) (hwc : W=c*Z) (hW : 0≤W) (hzZ : z≤Z) (hB : Real.log (Real.log Z)-Real.log (Real.log z) ≤ B) :
    (35/8:ℝ)*(∑ q ∈ largePrimes W z, ((q:ℝ)-1)⁻¹*fullSelbergDenominator (W/q)) ≤
      (100000/99999)*(mertensUnitLogBudget Z z (273/100-(1-c)) ε+
        (227/100)*(min B (12/Real.log z)+ε)) := by
  classical
  let A := largePrimes W z
  let S := largePrimes Z z
  let f := fun q : ℕ => unitLogWeight Z (273/100-(1-c)) q/(q:ℝ)
  let t := fun q : ℕ => if Z/100000<(q:ℝ) then 1/(q:ℝ) else 0
  have hc0 : 0<c := by linarith
  have hconst : 0<(273/100-(1-c)) := by linarith
  have hZ0 : 0<Z := by linarith
  have hWZ : W≤Z := hwc.trans_le (mul_le_of_le_one_left hZ0.le hc1)
  have hsub : A⊆S := by
    intro q h
    obtain ⟨hp,hl,hu⟩ := (mem_largePrimes (by linarith : 0≤W)).mp h
    exact (mem_largePrimes (by linarith : 0≤Z)).mpr ⟨hp,hl,hu.trans hWZ⟩
  have hpoint (q : ℕ) (hq : q ∈ A) :
      (35/8:ℝ)*(((q:ℝ)-1)⁻¹*fullSelbergDenominator (W/q)) ≤
      (100000/99999)*(f q+(227/100)*t q) := by
    obtain ⟨hp,hzq,hqW⟩ := (mem_largePrimes (by linarith : 0≤W)).mp hq
    have hq0 : (0:ℝ)<q := by exact_mod_cast hp.pos
    have hq1 : (0:ℝ)<q-1 := by linarith
    have hw : 0≤unitLogWeight Z (273/100-(1-c)) q := (unitLogWeight_pos hq0 (hqW.trans hWZ) hconst).le
    have hdiv : ((q:ℝ)-1)⁻¹ ≤ (100000/99999)/(q:ℝ) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hq1 hq0]; linarith only [hz,hzq]
    let v : ℝ := unitLogWeight Z (273/100-(1-c)) q + if Z/100000<(q:ℝ) then 227/100 else 0
    have hv : (35/8:ℝ)*fullSelbergDenominator (W/q) ≤ v := by
      have hlog : Real.log (W/q) ≤ Real.log Z-Real.log q-(1-c) := by
        rw [hwc,Real.log_div (mul_pos hc0 hZ0).ne' hq0.ne',Real.log_mul hc0.ne' hZ0.ne']
        linarith only [Real.log_le_sub_one_of_pos hc0]
      unfold v unitLogWeight
      by_cases hh : Z/100000 < (q:ℝ)
      · rw [if_pos hh]
        linarith only [hlog,cofactor_upper ((one_le_div hq0).mpr hqW)]
      · rw [if_neg hh,add_zero]
        have hlow : 50000≤W/q := by
          apply (le_div_iff₀ hq0).mpr; rw [hwc]
          linarith only [mul_le_mul_of_nonneg_right hc hZ0.le,le_of_not_gt hh]
        linarith only [hlog,fullSelbergDenominator_upper_273_from_50000 hlow]
    have hv0 : 0≤v := by unfold v; split_ifs <;> linarith only [hw]
    have h := mul_le_mul hv hdiv (inv_nonneg.mpr hq1.le) hv0
    dsimp only [f,t,v] at *
    split_ifs at * <;> convert h using 1 <;> ring
  have hsum := Finset.sum_le_sum hpoint
  rw [← Finset.mul_sum,← Finset.mul_sum] at hsum
  have hpoint0 (q : ℕ) (hq : q∈S) : 0≤f q + (227/100)*t q := by
    obtain ⟨hp,_,hqZ⟩ := (mem_largePrimes (by linarith : 0≤Z)).mp hq
    have h := (unitLogWeight_pos (by exact_mod_cast hp.pos : (0:ℝ)<q) hqZ hconst).le
    dsimp [f,t]; split_ifs <;> positivity
  have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q hq _ => hpoint0 q hq)
  have hf := mertens_unit_log_prime_closed hm he hz hzZ hconst
  have ht : ∑ q ∈ S, t q ≤ min B (12/Real.log z)+ε := by
    change (∑ q ∈ largePrimes Z z, if Z/100000<(q:ℝ) then 1/(q:ℝ) else 0) ≤ _
    rw [← Finset.sum_filter, ← min_add_add_right]
    apply le_min
    · have hsub' := Finset.filter_subset (fun p : ℕ => Z/100000<(p:ℝ)) (largePrimes Z z)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hsub' (by intros; positivity)).trans
        ((mertens_reciprocal_prime_closed hm he hz hzZ).trans (add_le_add_right hB _))
    · exact tail_reciprocal hm he hz hzZ
  have hs2 := hsum.trans (mul_le_mul_of_nonneg_left hs (by norm_num))
  rw [Finset.sum_add_distrib,← Finset.mul_sum] at hs2
  have hf' : ∑ q ∈ S, f q ≤ _ := hf
  linarith only [hs2,hf',ht]

end Subcubic.Pass103

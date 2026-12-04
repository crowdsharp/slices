import TwinJacobsthal.Pass179RankinPrimeInterval
import TwinJacobsthal.Pass178RankinRayScale
import Mathlib.Data.Real.Archimedean

namespace TwinJacobsthal.Pass179
open Pass170 Pass178
noncomputable section

def rankinShape (L : ℝ) : ℝ := L^4*(Real.log (Real.log L))^2/(Real.log L)^4

def rankinLengthReal (x : ℕ) : ℝ :=
  let L₁ := Real.log (x:ℝ)
  (124/10^6:ℝ)*(x:ℝ)*L₁^3*(Real.log (Real.log L₁))^2/(Real.log L₁)^4

def rankinLength (x : ℕ) : ℕ := ⌊rankinLengthReal x⌋₊

/-- Join the finite and ray scale factors at the common boundary. -/
theorem rankin_scale_of_half_index {n x : ℕ} (hn : 10^25 ≤ n)
    (hp₀ : ((n/2:ℕ):ℝ)*(Real.log ((n/2:ℕ):ℝ)+Real.log (Real.log ((n/2:ℕ):ℝ))-1) ≤ x)
    (hp₁ : (x:ℝ) ≤ ((n/2:ℕ):ℝ)*(Real.log ((n/2:ℕ):ℝ)+Real.log (Real.log ((n/2:ℕ):ℝ)))) :
    RankinFiniteScale n x := by
  by_cases hL : Real.log (n:ℝ) ≤ 600
  · obtain ⟨_,_,_,_,h⟩ := rankin_finite_scale_of_half_index hn hL hp₀ hp₁
    exact h
  · exact rankin_ray_scale_of_half_index (by omega) (le_of_lt (lt_of_not_ge hL)) hp₀ hp₁

theorem rankin_shape_ge_one {n : ℕ} (hn : 10^25 ≤ n) : 1 ≤ rankinShape (Real.log n) := by
  let L := Real.log (n:ℝ)
  have hnR : (10:ℝ)^25 ≤ n := by exact_mod_cast hn
  have hL : 27 ≤ L := by
    have h := rankin_first_endpoint_le_log_power.trans (Real.log_le_log (by positivity) hnR)
    norm_num [logEndpoint] at h
    linarith only [h]
  have hlog : 3 ≤ Real.log L := by
    apply (Real.le_log_iff_exp_le (by linarith only [hL])).mpr
    have he := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 3
    rw [← Real.exp_nat_mul] at he
    norm_num only [Nat.cast_ofNat,mul_one] at he
    linarith only [he,hL]
  have hlog' : 1 ≤ Real.log (Real.log L) := (Real.le_log_iff_exp_le (by linarith only [hlog])).mpr
    (Real.exp_one_lt_d9.trans_le (by linarith only [hlog])).le
  have hlogL := Real.log_le_sub_one_of_pos (show 0 < L by linarith only [hL])
  change 1 ≤ L^4*(Real.log (Real.log L))^2/(Real.log L)^4
  apply (le_div_iff₀ (pow_pos (by linarith only [hlog]) _)).mpr
  rw [one_mul,← mul_one ((Real.log L)^4)]
  exact mul_le_mul (pow_le_pow_left₀ (by linarith only [hlog]) (by linarith only [hlogL]) _)
    (by simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hlog' 2)
    zero_le_one (pow_nonneg (by linarith only [hL]) _)

/-- The floor in the manuscript's definition of `U` fits within the
certified scale margin on the finite and ray ranges. -/
theorem rankin_length_lower {n x : ℕ} (hn : 10^25 ≤ n)
    (hp₀ : ((n/2:ℕ):ℝ)*(Real.log ((n/2:ℕ):ℝ)+Real.log (Real.log ((n/2:ℕ):ℝ))-1) ≤ x)
    (hp₁ : (x:ℝ) ≤ ((n/2:ℕ):ℝ)*(Real.log ((n/2:ℕ):ℝ)+Real.log (Real.log ((n/2:ℕ):ℝ)))) :
    (611/10^7:ℝ)*(n:ℝ)*rankinShape (Real.log n) ≤ (rankinLength x:ℝ) := by
  let L := Real.log (n:ℝ)
  let u := Real.log (x:ℝ)
  have hnR : (10:ℝ)^25 ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith only [hnR]
  have hs := rankin_scale_of_half_index hn hp₀ hp₁
  change rankinShape L*(496/1000) ≤ ((x:ℝ)/n)*u^3*(Real.log (Real.log u))^2/(Real.log u)^4 at hs
  have hScale : (124/10^6:ℝ)*(496/1000)*(n:ℝ)*rankinShape L ≤ rankinLengthReal x := by
    have h := mul_le_mul_of_nonneg_left hs (show 0 ≤ (124/10^6:ℝ)*(n:ℝ) by positivity)
    change _ ≤ (124/10^6:ℝ)*(x:ℝ)*u^3*(Real.log (Real.log u))^2/(Real.log u)^4
    have he : (124/10^6:ℝ)*(n:ℝ)*(((x:ℝ)/n)*u^3*(Real.log (Real.log u))^2/(Real.log u)^4) =
        (124/10^6:ℝ)*(x:ℝ)*u^3*(Real.log (Real.log u))^2/(Real.log u)^4 := by
      calc
        _ = (124/10^6:ℝ)*(((x:ℝ)/n)*n)*u^3*(Real.log (Real.log u))^2/(Real.log u)^4 := by ring
        _ = _ := by rw [div_mul_cancel₀ _ hn₀.ne']
    rw [he] at h
    convert h using 1
    ring
  have hFloor := Nat.lt_floor_add_one (rankinLengthReal x)
  have hshape := rankin_shape_ge_one hn
  have hBig : (10:ℝ)^25 ≤ (n:ℝ)*rankinShape L := by
    exact hnR.trans (le_mul_of_one_le_right hn₀.le hshape)
  change rankinLengthReal x < (rankinLength x:ℝ)+1 at hFloor
  change (611/10^7:ℝ)*(n:ℝ)*rankinShape L ≤ (rankinLength x:ℝ)
  linarith only [hScale,hFloor,hBig]

/-- A sufficient finite-cell lower bound on the actual pre-rounded
length gives the corrected logarithmic input for the smooth term. -/
theorem rankin_log_length_add_two {x : ℕ} (hx : 0 < x)
    (hLength : (x:ℝ)/6 ≤ rankinLengthReal x) :
    Real.log (x:ℝ)-2 ≤ Real.log ((rankinLength x:ℝ)+2) := by
  have hxR : 0 < (x:ℝ) := by exact_mod_cast hx
  have hE := Real.sum_le_exp_of_nonneg (x:=(2:ℝ)) (by norm_num) 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at hE
  have hlog : Real.log (x:ℝ)-2 ≤ Real.log ((x:ℝ)/6) := by
    rw [Real.log_div hxR.ne' (by norm_num)]
    have he := (Real.log_le_iff_le_exp (show (0:ℝ)<6 by norm_num)).mpr (by linarith only [hE])
    linarith only [he]
  have hFloor := Nat.lt_floor_add_one (rankinLengthReal x)
  change rankinLengthReal x < (rankinLength x:ℝ)+1 at hFloor
  exact hlog.trans (Real.log_le_log (by positivity) (by linarith only [hFloor,hLength]))

theorem rankin_smooth_length_correction {x : ℕ} {s A : ℝ} (hx : 0 < x)
    (hLength : (x:ℝ)/6 ≤ rankinLengthReal x) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1/3) :
    Real.exp (-s*Real.log ((rankinLength x:ℝ)+2)+A) ≤ 2*Real.exp (-s*Real.log (x:ℝ)+A) := by
  have hl := mul_le_mul_of_nonneg_left (rankin_log_length_add_two hx hLength) hs₀
  have hlog : (2/3:ℝ) ≤ Real.log 2 := by
    have h := log_two_bounds.1
    change ((6931471805599/10^13:ℚ):ℝ) ≤ Real.log 2 at h
    push_cast at h
    linarith only [h]
  have he : Real.exp (2/3) ≤ 2 := (Real.le_log_iff_exp_le (by norm_num)).mp hlog
  calc
    _ ≤ Real.exp (2/3+(-s*Real.log (x:ℝ)+A)) := Real.exp_le_exp.mpr (by nlinarith only [hl,hs₁])
    _ = Real.exp (2/3)*Real.exp (-s*Real.log (x:ℝ)+A) := Real.exp_add ..
    _ ≤ _ := mul_le_mul_of_nonneg_right he (Real.exp_pos _).le

end
end TwinJacobsthal.Pass179

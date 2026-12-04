import TwinJacobsthal.Pass107PrimeKernel
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
namespace TwinJacobsthal.Pass107
open Set MeasureTheory
noncomputable section

private theorem cut_mono (u : ℝ) : Monotone (fun x => cut x u) := by
  intro a b h; dsimp only [cut]; split_ifs <;> norm_num <;> linarith

theorem cut_integral {a b : ℝ} (h : a≤b) (u : ℝ) :
    (∫ x in a..b, cut x u)=max (b-u) 0-max (a-u) 0 := by
  have zero {a b : ℝ} (h : a≤b) (H : b≤u) : (∫ x in a..b,cut x u)=0 := by
    apply intervalIntegral.integral_zero_ae
    have hne : ∀ᵐ x : ℝ, x≠u := by simp [ae_iff]
    filter_upwards [hne] with x hx
    rw [uIoc_of_le h]; intro hm
    simp [cut,show ¬u≤x by have := hm.2; intro he; exact hx (by linarith)]
  have one {a b : ℝ} (h : a≤b) (H : u≤a) : (∫ x in a..b,cut x u)=b-a := by
    have hh : (∫ x in a..b,cut x u)=(∫ _ in a..b,(1:ℝ)) := intervalIntegral.integral_congr (by
      intro x hx; rw [uIcc_of_le h] at hx; exact if_pos (H.trans hx.1))
    simpa using hh
  by_cases hu : b≤u
  · rw [zero h hu,max_eq_right (by linarith : b-u≤0),max_eq_right (by linarith : a-u≤0),sub_zero]
  by_cases hl : u≤a
  · rw [one h hl,max_eq_left (by linarith : 0≤b-u),max_eq_left (by linarith : 0≤a-u)]; ring
  rw [← intervalIntegral.integral_add_adjacent_intervals (b:=u) (cut_mono u).intervalIntegrable (cut_mono u).intervalIntegrable,
    zero (by linarith) le_rfl,one (by linarith) le_rfl,max_eq_left (by linarith : 0≤b-u),max_eq_right (by linarith : a-u≤0)]
  ring

theorem cdf_integral (P : Finset ℕ) (t : ℕ → ℝ) {a b : ℝ} (h : a≤b) :
    (∫ x in a..b,cdf P t x)=expectation P t (fun v => max (b-v) 0-max (a-v) 0) := by
  unfold cdf expectation
  rw [intervalIntegral.integral_finset_sum (f:=fun D x => atom P D*cut x (∑ p ∈ D,t p))
    (fun D _ => ((cut_mono _).intervalIntegrable).const_mul (atom P D))]
  simp_rw [intervalIntegral.integral_const_mul,cut_integral h]

theorem cdf_first_integral {P : Finset ℕ} {t : ℕ → ℝ} (ht : ∀ p∈P,0≤t p) {x : ℝ} (hx : 0≤x) :
    x*cdf P t x-(∫ u in (0:ℝ)..x,cdf P t u)=expectation P t (fun v => v*cut x v) := by
  rw [cdf_integral _ _ hx,cdf,expectation,expectation,expectation,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro D hD
  let v := ∑ p ∈ D,t p
  have hv : 0≤v := Finset.sum_nonneg (fun p hp => ht p (Finset.mem_powerset.mp hD hp))
  change x*(atom P D*cut x v)-atom P D*(max (x-v) 0-max (0-v) 0)=atom P D*(v*cut x v)
  rw [max_eq_right (by linarith : 0-v≤0)]
  by_cases h : v≤x
  · simp [cut,h,max_eq_left (sub_nonneg.mpr h)]; ring
  · simp [cut,h,max_eq_right (by linarith : x-v≤0)]

theorem cdf_delay_integral (P : Finset ℕ) (t : ℕ → ℝ) (x : ℝ) :
    (∫ u in (x-1)..x,cdf P t u)=expectation P t (fun v => clipped (x-v)) := by
  rw [cdf_integral _ _ (by linarith)]
  unfold expectation; apply Finset.sum_congr rfl; intro D _
  congr 1; dsimp only [clipped]; simp only [max_def,min_def]; split_ifs <;> linarith

end
end TwinJacobsthal.Pass107

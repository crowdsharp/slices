import TwinJacobsthal.Pass107Integral
import TwinJacobsthal.Pass107ModelIntegral
namespace TwinJacobsthal.Pass107
open Goldbach Goldbach.ArithmeticSupports Goldbach.LogDP MeasureTheory
noncomputable section

private theorem repeated_cost {q : ℕ} (hq : 1<(q:ℝ)) :
    (∑ p ∈ roughPrimes q,logTime q p*(2/(p:ℝ))^2)≤(905/1000)/Real.log q := by
  have hL := Real.log_pos hq
  have hpoint (p : ℕ) (hp : p∈roughPrimes q) :
      logTime q p*(2/(p:ℝ))^2*Real.log q ≤ 2*gPrimeLogTerm p := by
    obtain ⟨_,h5,hpr⟩ := mem_roughPrimes.mp hp
    have hR : (5:ℝ)≤p := by exact_mod_cast h5
    rw [gPrimeLogTerm,if_pos ⟨hpr,h5⟩,gPrimeLogWeight,logTime]
    have H : (1:ℝ)/(p:ℝ)^2 ≤ 1/((p:ℝ)*((p:ℝ)-1)) := one_div_le_one_div_of_le
      (mul_pos (by linarith) (by linarith)) (by nlinarith)
    have H' := mul_le_mul_of_nonneg_left H (Real.log_nonneg (by linarith : (1:ℝ)≤p))
    have E : Real.log p/Real.log q*(2/(p:ℝ))^2*Real.log q=4*Real.log p*(1/(p:ℝ)^2) := by
      field_simp [hL.ne',show (p:ℝ)≠0 by linarith]; ring
    rw [E]; simp only [div_eq_mul_inv] at H' ⊢; linarith only [H']
  apply (le_div_iff₀ hL).mpr
  rw [Finset.sum_mul]
  have h := Finset.sum_le_sum hpoint
  rw [←Finset.mul_sum] at h
  have hG := gPrimeLogTerm_summable.sum_le_tsum (roughPrimes q) (fun p _ => gPrimeLogTerm_nonneg p)
  change (∑ p ∈ roughPrimes q,gPrimeLogTerm p)≤gPrimeLogSum at hG
  linarith only [h,hG,gPrimeLogSum_enclosure.2]

theorem expectation_error {P : Finset ℕ} (hP : ∀ p∈P,3≤p) {t : ℕ → ℝ} {F G : ℝ → ℝ}
    {a b : ℝ} (h : ∀ u,a≤F u-G u ∧ F u-G u≤b) :
    a≤expectation P t F-expectation P t G ∧ expectation P t F-expectation P t G≤b := by
  unfold expectation
  rw [←Finset.sum_sub_distrib]
  simp_rw [←mul_sub]
  have Hlo := Finset.sum_le_sum (fun D (hD:D∈P.powerset) =>
    mul_le_mul_of_nonneg_left (h (∑ p ∈ D,t p)).1 (atom_nonneg hP hD))
  have Hhi := Finset.sum_le_sum (fun D (hD:D∈P.powerset) =>
    mul_le_mul_of_nonneg_left (h (∑ p ∈ D,t p)).2 (atom_nonneg hP hD))
  rw [←Finset.sum_mul,atom_total hP,one_mul] at Hlo Hhi
  exact ⟨Hlo,Hhi⟩

def arithmetic (q : ℕ) (x : ℝ) := normalizedJ (roughPrimes q) ((q:ℝ)^x)

theorem arithmetic_renewal {q : ℕ} (hq : 1<(q:ℝ)) {x : ℝ} (hx : 0≤x) :
    let J := arithmetic q
    let r := x*J x-(∫ u in (0:ℝ)..x,J u)-2*(∫ u in (x-1)..x,J u);
    -(53/10)/Real.log q≤r ∧ r≤(6905/1000)/Real.log q := by
  let P := roughPrimes q
  let t := logTime q
  have hP (p : ℕ) (hp : p∈P) : 3≤p := by have := (mem_roughPrimes.mp hp).2.1; omega
  have ht (p : ℕ) (hp : p∈P) : 0≤t p := div_nonneg
    (Real.log_nonneg (by exact_mod_cast (show 1≤p by have := hP p hp; omega))) (Real.log_pos hq).le
  have eqn : arithmetic q=cdf P t := funext (fun y => (cdf_eq_normalized hP hq y).symm)
  have H := size_bias_error hP ht x
  dsimp only at H
  rw [shifted_sum] at H
  have E := expectation_error (t:=t) hP (F:=fun u => prefixMean P t (x-u))
    (G:=fun u => 2*clipped (x-u)) (fun u => prefix_error hq (x-u))
  have twice : expectation P t (fun u => 2*clipped (x-u)) =
      2*expectation P t (fun u => clipped (x-u)) := by
    unfold expectation; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro D _; ring
  rw [twice] at E
  dsimp only
  rw [eqn,cdf_first_integral ht hx,cdf_delay_integral]
  have hc := repeated_cost hq
  change (∑ p ∈ P,t p*(2/(p:ℝ))^2)≤_ at hc
  simp only [div_eq_mul_inv] at E H hc ⊢
  constructor <;> linarith only [H.1,H.2,E.1,E.2,hc]

theorem arithmetic_residual {q : ℕ} (hq : Real.exp 6000≤(q:ℝ)) {x : ℝ} (hx : 0≤x) :
    |x*arithmetic q x-(∫ u in (0:ℝ)..x,arithmetic q u)-2*(∫ u in (x-1)..x,arithmetic q u)|≤1151/1000000 := by
  have hr : 1<(q:ℝ) := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hL : 6000≤Real.log (q:ℝ) := (Real.le_log_iff_exp_le (by linarith)).mpr hq
  have e := arithmetic_renewal hr hx
  dsimp only at e
  have hi := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤6905/1000) (by norm_num : (0:ℝ)<6000) hL
  have lo := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤53/10) (by norm_num : (0:ℝ)<6000) hL
  rw [neg_div] at e
  exact abs_le.mpr ⟨by linarith only [e.1,lo],by linarith only [e.2,hi]⟩

end
end TwinJacobsthal.Pass107

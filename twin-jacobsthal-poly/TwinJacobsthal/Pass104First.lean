import TwinJacobsthal.Pass104Window
import TwinJacobsthal.Pass104Base

open Goldbach Goldbach.ArithmeticSupports Goldbach.LogDP Set
namespace TwinJacobsthal.Pass104
open Pass103
noncomputable section

theorem signed_first_layer {q : ℕ} (hq : 5≤q) {W : ℝ} (hW : 0≤W) (hW2 : W≤(q:ℝ)^2) :
    Pass101.signedFour q W = sieveV q*J0Inclusive W -
      weightedJWindow q W (fun p => sieveV q*J0Inclusive (W/p)) := by
  let B := roughPrimes (⌊W⌋₊+1) \ roughPrimes q
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (by omega : 1≤q)
  have hb : B = primeJWindow q W := cubic_missing_eq_window hq hW
  have hB (p : ℕ) (hp : p∈B) : (q:ℝ) ≤ p := ((mem_primeJWindow hW).mp (hb ▸ hp)).2.1
  let w := fun D : Finset ℕ => (-1:ℝ)^D.card*(∏ p ∈ D, jWeight p)
  have h5 := J0Inclusive_weighted_powerset_truncate (B:=B) w hq1 hB (by decide : 2≤5)
    (hW2.trans (pow_le_pow_right₀ hq1 (by decide : 2≤5)))
  have h2 := J0Inclusive_weighted_powerset_truncate (B:=B) w hq1 hB (by decide : 2≤2) hW2
  have he : B.powerset.filter (fun D => D.card<2)=B.powerset.filter (fun D => D.card≤1) := by
    ext D; simp only [Finset.mem_filter,and_congr_right_iff]; intro _; omega
  rw [he] at h2
  unfold Pass101.signedFour
  change _*(∑ D ∈ B.powerset.filter (fun D => D.card<5),w D*J0Inclusive (W/(primeProduct D:ℝ)))=_
  rw [←h5,h2,Pass101.density_eq_V]
  change sieveV q*(∑ D ∈ B.powerset.filter (fun D => D.card≤1), (-1:ℝ)^D.card*(∏ p ∈ D, jWeight p)*J0Inclusive (W/(primeProduct D:ℝ)))=_
  rw [← J0Inclusive_first_order_eq_low_layers,hb,mul_sub,Finset.mul_sum,weightedJWindow]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  ring

theorem finite_first_error {q : ℕ} (hq : Real.exp 6000≤(q:ℝ)) {X : ℝ} (hx : 1≤X) (hu : X≤2) :
    let W := (q:ℝ)^X
    let L := Real.log q
    let F := fun t : ℝ => coefficient*((Real.log W-Real.log t)/L)^2
    |Pass101.signedFour q W - (coefficient*X^2 - weightedJWindow q W F)| ≤
      (9/10000)*(1+firstMass (primeJWindow q W) jWeight) := by
  let W := (q:ℝ)^X
  let L := Real.log q
  have hqr : (5:ℝ)≤q := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hq1 : (1:ℝ)<q := by linarith
  have hW1 : 1≤W := Real.one_le_rpow hq1.le (by linarith)
  have hW2 : W≤(q:ℝ)^2 := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hq1.le (show X≤(2:ℕ) from hu)
  have hL : 0<L := Real.log_pos hq1
  have hlog : Real.log W = X*L := Real.log_rpow (by linarith) _
  have h0 := zeroth_approximation hq (by linarith : 0≤X) hu hW1 hlog
  let g := fun p : ℝ => sieveV q*J0Inclusive (W/p)
  let f := fun p : ℝ => coefficient*((Real.log W-Real.log p)/L)^2
  have hp (p : ℕ) (hp : p∈primeJWindow q W) : |g p-f p|≤9/10000 := by
    obtain ⟨_,hl,hh⟩ := (mem_primeJWindow (by linarith : 0≤W)).mp hp
    have hp0 : 0<(p:ℝ) := by linarith
    have ha := Real.log_le_log hp0 hh
    have hb := Real.log_nonneg (show 1≤(p:ℝ) by linarith)
    have hY : (Real.log W-Real.log p)/L≤X := (div_le_iff₀ hL).mpr (by linarith)
    apply zeroth_approximation hq (div_nonneg (sub_nonneg.mpr ha) hL.le) (hY.trans hu) ((one_le_div hp0).mpr hh)
    rw [Real.log_div (by linarith : W≠0) hp0.ne']; change _ = (_ / L)*L; field_simp
  have hwt (p : ℕ) (hp : p∈primeJWindow q W) : 0≤jWeight p :=
    jWeight_nonneg (by have := ((mem_primeJWindow (by linarith : 0≤W)).mp hp).2.1; exact_mod_cast (show (3:ℝ)≤p by linarith))
  have hsum : |weightedJWindow q W g-weightedJWindow q W f| ≤ (9/10000)*firstMass (primeJWindow q W) jWeight := by
    unfold weightedJWindow firstMass
    rw [←Finset.sum_sub_distrib,Finset.mul_sum]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply Finset.sum_le_sum
    intro p hmem
    rw [←mul_sub,abs_mul,abs_of_nonneg (hwt p hmem),mul_comm (9/10000:ℝ)]
    exact mul_le_mul_of_nonneg_left (hp p hmem) (hwt p hmem)
  have hs := signed_first_layer (by exact_mod_cast hqr : 5≤q) (by linarith : 0≤W) hW2
  change Pass101.signedFour q W=_-weightedJWindow q W g at hs
  change |Pass101.signedFour q W-(coefficient*X^2-weightedJWindow q W f)|≤_
  rw [hs]
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp hsum).1,(abs_le.mp hsum).2,(abs_le.mp h0).1,(abs_le.mp h0).2]

end
end TwinJacobsthal.Pass104

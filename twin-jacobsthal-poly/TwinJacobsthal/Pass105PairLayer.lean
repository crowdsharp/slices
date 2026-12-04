import TwinJacobsthal.Pass105PairKernel
import TwinJacobsthal.Pass105PairCounting

open Goldbach Goldbach.ArithmeticSupports Goldbach.LogDP
namespace TwinJacobsthal.Pass105
open Pass103 Pass104
noncomputable section

def pairLayer (q : ℕ) (W : ℝ) :=
  ∑ D ∈ (primeJWindow q W).powersetCard 2,
    (∏ p ∈ D, jWeight p)*(sieveV q*J0Inclusive (W/(primeProduct D:ℝ)))

theorem signed_pair_identity {q : ℕ} (hq : 5≤q) {W : ℝ} (hW : 0≤W) (hu : W≤(q:ℝ)^3) :
    Pass101.signedFour q W = sieveV q*J0Inclusive W -
      weightedJWindow q W (fun p => sieveV q*J0Inclusive (W/p))+pairLayer q W := by
  let B := roughPrimes (⌊W⌋₊+1) \ roughPrimes q
  have hq1 : (1:ℝ)≤q := by exact_mod_cast (by omega : 1≤q)
  have hb : B=primeJWindow q W := cubic_missing_eq_window hq hW
  have hB (p : ℕ) (hp : p∈B) : (q:ℝ)≤p := ((mem_primeJWindow hW).mp (hb ▸ hp)).2.1
  let w := fun D : Finset ℕ => (-1:ℝ)^D.card*(∏ p ∈ D,jWeight p)
  have h5 := J0Inclusive_weighted_powerset_truncate (B:=B) w hq1 hB (by decide : 2≤5)
    (hu.trans (pow_le_pow_right₀ hq1 (by decide : 3≤5)))
  unfold Pass101.signedFour
  change _*(∑ D ∈ B.powerset.filter (fun D => D.card<5),w D*J0Inclusive (W/(primeProduct D:ℝ)))=_
  rw [←h5,Pass101.density_eq_V]
  change sieveV q*(∑ D ∈ B.powerset,(-1:ℝ)^D.card*(∏ p ∈ D,jWeight p)*J0Inclusive (W/(primeProduct D:ℝ)))=_
  rw [J0Inclusive_signed_sum_closed_cubic jWeight hq1 hB hu]
  have he : B.powerset.filter (fun D => D.card=2)=B.powersetCard 2 := by
    ext D; simp only [Finset.mem_filter,Finset.mem_powerset,Finset.mem_powersetCard]
  rw [he,hb,mul_add,mul_sub,Finset.mul_sum,Finset.mul_sum,weightedJWindow,pairLayer]
  congr 1
  · congr 1; apply Finset.sum_congr rfl; intro p _; ring
  · apply Finset.sum_congr rfl; intro D _; ring

theorem pair_layer_upper {q : ℕ} (hq : Real.exp 6000≤(q:ℝ)) {X : ℝ} (hx : 2≤X) (hu : X≤3) :
    pairLayer q ((q:ℝ)^X) ≤ 258/10000 := by
  let W := (q:ℝ)^X
  let B := primeJWindow q W
  let f := fun p : ℕ => jWeight p * pairWeight q p
  let F := fun D : Finset ℕ => (∏ p ∈ D,jWeight p)*(sieveV q*J0Inclusive (W/(primeProduct D:ℝ)))
  have hq1 : (5:ℝ)≤q := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hW : 0<W := Real.rpow_pos_of_pos (by linarith) _
  have hW2 : (q:ℝ)^2≤W := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ)≤q) (show ((2:ℕ):ℝ)≤X from hx)
  have hW3 : W≤(q:ℝ)^3 := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ)≤q) (show X≤((3:ℕ):ℝ) from hu)
  have hp (p : ℕ) (h : p∈B) : (q:ℝ)≤p := ((mem_primeJWindow hW.le).mp h).2.1
  have hw (p : ℕ) (h : p∈B) : 0≤jWeight p := jWeight_nonneg (by exact_mod_cast (show (3:ℝ)≤p by linarith [hp p h]))
  have hC : 0≤coefficient := (div_pos (Real.exp_pos _) (by norm_num)).le
  have hC' : coefficient≤158/1000 := by unfold coefficient; linarith only [initial_coefficient.2]
  have hpoint (p : ℕ) (hp' : p∈B) (r : ℕ) (hr' : r∈B) :
      (if p≠r then F {p,r} else 0) ≤ coefficient*(f p*f r)+(9/10000)*(jWeight p*jWeight r) := by
    have hpr := mul_nonneg (hw p hp') (hw r hr')
    by_cases hd : p≠r
    · rw [if_pos hd]
      have hh := mul_le_mul_of_nonneg_left (pair_kernel_bound hq (hp p hp') (hp r hr') hW3) hpr
      simp only [F,primeProduct,Finset.prod_insert (Finset.not_mem_singleton.mpr hd),Finset.prod_singleton,Nat.cast_mul]
      dsimp [f]; linarith only [hh]
    · rw [if_neg hd]
      exact add_nonneg (mul_nonneg hC (mul_nonneg (mul_nonneg (hw p hp') (weight_nonneg ..)) (mul_nonneg (hw r hr') (weight_nonneg ..))))
        (mul_nonneg (by norm_num) hpr)
  have hs := Finset.sum_le_sum (fun p (h:p∈B) => Finset.sum_le_sum (hpoint p h))
  have he (w : ℕ → ℝ) (k : ℝ) : (∑ p ∈ B, ∑ r ∈ B, k*(w p*w r))=k*(∑ p ∈ B,w p)^2 := by
    simp only [sq,Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl; intro p _; apply Finset.sum_congr rfl; intro r _; ring
  simp only [Finset.sum_add_distrib,he] at hs
  rw [←orderedSubsetSum_two,orderedSubsetSum_factorial] at hs
  norm_num only [Nat.factorial, Nat.cast_ofNat,Nat.cast_one,Nat.cast_mul,Nat.reduceMul,mul_one] at hs
  have h1 := pair_moment_upper hq hW2
  change (∑ p ∈ B, f p)≤546/1000 at h1
  have hn : 0≤∑ p ∈ B,f p := Finset.sum_nonneg (fun p h => mul_nonneg (hw p h) (weight_nonneg ..))
  have hs1 := mul_le_mul hC' (pow_le_pow_left₀ hn h1 2) (sq_nonneg _) (by norm_num)
  have hcut : (q:ℝ)≤W := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ)≤q) (by linarith : 1≤X)
  have hm := (abs_le.mp (mass_error hq hcut)).2
  rw [jWindowModel,Real.log_rpow (by linarith : 0<(q:ℝ)),Real.log_mul (by linarith) (Real.log_pos (by linarith : (1:ℝ)<q)).ne'] at hm
  have h3 := Real.log_le_log (by linarith : 0<X) hu
  have hM : (∑ p ∈ B,jWeight p)≤22/10 := by
    change firstMass (primeJWindow q W) jWeight≤22/10
    linarith only [hm,h3,log_three_enclosure_pass34.2]
  have hsm := pow_le_pow_left₀ (Finset.sum_nonneg hw) hM 2
  change (∑ D ∈ B.powersetCard 2,F D)≤_
  linarith only [hs,hs1,hsm]

end
end TwinJacobsthal.Pass105

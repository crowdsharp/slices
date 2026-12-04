import TwinJacobsthal.Pass107Renewal
namespace TwinJacobsthal.Pass107
open Goldbach Goldbach.LogDP Goldbach.ArithmeticSupports Pass103 MeasureTheory Set
noncomputable section

private theorem prime_valid (q : ℕ) (p : ℕ) (hp : p∈roughPrimes q) : 3≤p := by
  have := (mem_roughPrimes.mp hp).2.1; omega

theorem arithmetic_mono {q : ℕ} (hq : 1≤(q:ℝ)) : Monotone (arithmetic q) :=
  fun _ _ h => normalizedJ_mono_cutoff (prime_valid q) (Real.rpow_le_rpow_of_exponent_le hq h)

theorem arithmetic_signed_gap {q : ℕ} (hq : Real.exp 6000≤(q:ℝ)) {x : ℝ} (hu : x≤5) :
    0≤arithmetic q x-Pass101.signedFour q ((q:ℝ)^x) ∧
    arithmetic q x-Pass101.signedFour q ((q:ℝ)^x)≤1/1000000000 := by
  have e := Real.sum_le_exp_of_nonneg (x:=(6000:ℝ)) (by norm_num) 5
  norm_num [Finset.sum_range_succ,Nat.factorial] at e
  have hqr : (2000000004:ℝ)≤q := by linarith
  have q19 : 19≤q := by exact_mod_cast (show (19:ℝ)≤q by linarith)
  let W := (q:ℝ)^x
  have hW : 0<W := Real.rpow_pos_of_pos (by linarith) _
  by_cases h : (q:ℝ)≤W
  · have hmax : W≤(q:ℝ)^5 := by simpa only [Real.rpow_natCast] using
        Real.rpow_le_rpow_of_exponent_le (by linarith : (1:ℝ)≤q) (show x≤((5:ℕ):ℝ) from hu)
    have g := Pass99.signed_four_gap q19 h hmax
    change 0≤arithmetic q x-Pass101.signedFour q W ∧ arithmetic q x-Pass101.signedFour q W ≤ (2/((q:ℝ)-4))*arithmetic q x at g
    have hj := normalizedJ_bounds (prime_valid q) W
    have H : 2/((q:ℝ)-4)≤1/1000000000 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have ht := mul_le_mul H hj.2 hj.1 (by norm_num)
    exact ⟨g.1,by change arithmetic q x-Pass101.signedFour q W≤_; change _*arithmetic q x≤_ at ht; linarith only [g.2,ht]⟩
  · have hh := Pass101.support_below (q:=q) hW.le (lt_of_not_ge h)
    change 0≤normalizedJ (roughPrimes q) W-Pass101.signedFour q W ∧ normalizedJ (roughPrimes q) W-Pass101.signedFour q W ≤ _
    rw [Pass101.signed_below hW.le (lt_of_not_ge h),normalizedJ,hh,Pass101.density_eq_V]; norm_num

def err (q : ℕ) (x : ℝ) := |arithmetic q x-model coefficient x|

theorem err_seed0 {q : ℕ} (hq : Real.exp 6000≤(q:ℝ)) {x : ℝ} (h : x∈Icc (0:ℝ) 1) :
    err q x≤357/1000000 := by
  have g := arithmetic_signed_gap hq (show x≤5 by linarith [h.2])
  have s := signed_base_comparison hq h.1 h.2
  exact abs_le.mpr ⟨by linarith only [g.1,s.1],by linarith only [g.2,s.2]⟩

theorem err_seed1 {q : ℕ} (hq : Real.exp 6000≤(q:ℝ)) {x : ℝ} (h : x∈Icc (1:ℝ) 2) :
    err q x≤2251/1000000 := by
  have g := arithmetic_signed_gap hq (show x≤5 by linarith [h.2])
  have s := abs_le.mp (Pass104.signed_through_two hq (by linarith [h.1] : 0≤x) h.2)
  exact abs_le.mpr ⟨by linarith only [g.1,s.1],by linarith only [g.2,s.2]⟩

theorem err_bound (q : ℕ) {x : ℝ} (h : x∈Icc (0:ℝ) 5) : err q x≤2 := by
  have hc : 0<coefficient := div_pos (Real.exp_pos _) (by norm_num)
  have m := (model_increases hc).monotoneOn
  have lo := m (by norm_num : (0:ℝ)∈Icc 0 5) h h.1
  have hi := m h (by norm_num : (5:ℝ)∈Icc 0 5) h.2
  rw [show model coefficient 0=0 by simp [model]] at lo
  have J := normalizedJ_bounds (prime_valid q) ((q:ℝ)^x)
  change 0≤arithmetic q x ∧ arithmetic q x≤1 at J
  exact abs_le.mpr ⟨by linarith only [J.1,hi,model_at_five.2],by linarith only [J.2,lo]⟩

theorem err_integrable {q : ℕ} (hq : 1≤(q:ℝ)) (a b : ℝ) : IntervalIntegrable (err q) volume a b :=
  ((arithmetic_mono hq).intervalIntegrable.sub ((model_cont coefficient).intervalIntegrable ..)).abs

theorem err_renewal {q : ℕ} (hq : Real.exp 6000≤(q:ℝ)) {x : ℝ} (hx : x∈Icc (2:ℝ) 5) :
    x*err q x≤1151/1000000+(∫ u in (0:ℝ)..x,err q u)+2*(∫ u in (x-1)..x,err q u) := by
  let J := arithmetic q
  let j := model coefficient
  let d := fun u => J u-j u
  have hq1 : (1:ℝ)≤q := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hx0 : 0≤x := by linarith [hx.1]
  have integral (a b : ℝ) : (∫ u in a..b,d u)=(∫ u in a..b,J u)-(∫ u in a..b,j u) :=
    intervalIntegral.integral_sub (arithmetic_mono hq1).intervalIntegrable ((model_cont coefficient).intervalIntegrable ..)
  have H := abs_le.mp (arithmetic_residual hq hx0)
  have hm := model_renewal coefficient (by linarith [hx.1] : 1≤x) hx.2
  have A := abs_le.mp (intervalIntegral.abs_integral_le_integral_abs (f:=d) (μ:=volume) hx0)
  have B := abs_le.mp (intervalIntegral.abs_integral_le_integral_abs (f:=d) (μ:=volume) (by linarith : x-1≤x))
  change -(∫ u in (0:ℝ)..x,err q u)≤_ ∧ _≤(∫ u in (0:ℝ)..x,err q u) at A
  change -(∫ u in (x-1)..x,err q u)≤_ ∧ _≤(∫ u in (x-1)..x,err q u) at B
  rw [integral] at A B
  change x*j x=(∫ u in (0:ℝ)..x,j u)+2*(∫ u in (x-1)..x,j u) at hm
  change _ ≤ x*J x-(∫ u in (0:ℝ)..x,J u)-2*(∫ u in (x-1)..x,J u) ∧ _ ≤ _ at H
  change x*|J x-j x|≤_
  rcases le_total (J x) (j x) with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]; linarith only [A.1,B.1,H.1,hm]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith only [A.2,B.2,H.2,hm]

end
end TwinJacobsthal.Pass107

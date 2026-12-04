import TwinJacobsthal.Stage1Fifth54Checked
import TwinJacobsthal.Stage1Fifth58Applications

namespace TwinJacobsthal.Stage1

open Filter Goldbach.ArithmeticSupports Pass128
open scoped Topology
open private priority_two_real_wheel from TwinJacobsthal.Stage1PriorityTwoApplications
open private sweep_caps_eq from TwinJacobsthal.Stage1NinthHalf3000Applications
open private wheel_bounds_of_right_neighborhood closed_cutoff_support from
  TwinJacobsthal.Stage1PriorityTwoClosedCutoffs

noncomputable section

def fifth54Caps : SweepCaps := ⟨980441236/10^9,47863165/10^9⟩

theorem priority_two_fifth_54_weight {z : ℝ} (hz : 1009 ≤ z)
    (hl : 54 ≤ Real.log z) (hu : Real.log z ≤ 6000) :
    SweepWeight false z (z^5) fifth54Caps := by
  have hHeight : (Fifth54.cells 251).height = 54 := by decide +kernel
  have hTick : (Fifth54.cells 251).tick = 640 := by decide +kernel
  have hSign : (Fifth54.cells 251).upper = false := by decide +kernel
  have hMain : (Fifth54.cells 251).caps.main = fifth54Caps.main := by decide +kernel
  have hRho : (Fifth54.cells 251).caps.rho = fifth54Caps.rho := by decide +kernel
  have hCaps := sweep_caps_eq _ _ hMain hRho
  have hw := Fifth54.all_cells 251 le_rfl hz (by simpa only [hHeight,Rat.cast_ofNat] using hl) hu
  have ht : sweepMeshLevel z 640 = z^5 := by
    unfold sweepMeshLevel
    rw [show ((640:ℕ):ℝ)/128 = 5 by norm_num]
    exact Real.rpow_natCast z 5
  simpa only [hSign,hCaps,hTick,ht] using hw

private theorem fifth_54_density {z : ℝ} (hz : 1009 ≤ z) (hl : 54 ≤ Real.log z) :
    (243/100:ℝ) ≤ sieveV z*(Real.log z)^2 := by
  have h := (bounded_volterra_density_sound (height:=54) none hz (by simpa) (by simp)).1
  simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ).mpr
    (show (243/100:ℚ) ≤ (boundedVolterraDensity 54 none).1 by decide +kernel)).trans h

theorem priority_two_fifth_54_ray_count {z : ℝ} (hz : 1009 ≤ z) (hl : 54 ≤ Real.log z)
    (B : ℕ → Finset ℕ) (L : ℕ) (hL : (688/600:ℝ)*z^5 ≤ L)
    (hB : ∀ p ∈ strictSievePrimes z, ∀ t ∈ B p, t < p)
    (hCard : ∀ p ∈ strictSievePrimes z, (B p).card ≤ 2) :
    (9/1000:ℝ)*((L:ℝ)-(688/600:ℝ)*z^5)/(Real.log z)^2 ≤ strictIntervalCount z B L := by
  by_cases hu : Real.log z < 58
  · have h := sweep_interval_table_bound (factor:=921/50000) (sigma:=243/100) (K:=688/600)
      (by linarith : 1 < z) (by positivity)
      (priority_two_fifth_54_weight hz hl (by linarith)) (by norm_num)
      (by norm_num [fifth54Caps]) (by norm_num)
      (fifth_54_density hz hl) (by norm_num [fifth54Caps]) B L hL hB hCard
    apply le_trans _ h
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num) (sub_nonneg.mpr hL)) (sq_nonneg _)
  · exact priority_two_fifth_58_ray_count hz (le_of_not_gt hu) B L hL hB hCard

theorem priority_two_fifth_54_ray_wheel {z : ℝ} (hz : 1009 ≤ z) (hl : 54 ≤ Real.log z)
    {ps : List ℕ} (hp : PrimeSupport ps) (hb : ∀ p ∈ ps, 5 ≤ p)
    (hCard : ps.toFinset.card = (strictSievePrimes z).card) :
    (pairedJacobsthal (6*ps.prod):ℝ) ≤ (688/100:ℝ)*z^5 ∧
      (twinJacobsthal (6*ps.prod):ℝ) ≤ (688/100:ℝ)*z^5 := by
  by_cases hu : Real.log z < 58
  · have hZ1 := pow_le_pow_right₀ (by linarith : 1 ≤ z) (by decide : (1:ℕ) ≤ 5)
    rw [pow_one] at hZ1
    have hZ : (150:ℝ) ≤ z^5 := (by linarith : (150:ℝ) ≤ z).trans hZ1
    exact priority_two_real_wheel (K:=57/50) (f:=921/50000) (by linarith) (by positivity)
      (priority_two_fifth_54_weight hz hl (by linarith)) (by norm_num)
      (by norm_num [fifth54Caps]) (by norm_num)
      (fifth_54_density hz hl) (by norm_num [fifth54Caps]) (by linarith only [hZ]) hp hb hCard
  · exact priority_two_fifth_58_ray_wheel hz (le_of_not_gt hu) hp hb hCard

private theorem log_1009_le_54 : Real.log (1009:ℝ) ≤ 54 := by
  have h := (Subcubic.Pass110.log_bounds 1009 (by decide)).2
  exact h.trans (Rat.cast_le.mpr
    (show Subcubic.Pass110.upperLog 1009 ≤ (54:ℚ) by decide +kernel))

theorem priority_two_fifth_54_closed_wheel {n : ℕ} (hl : 54 ≤ Real.log (n:ℝ))
    {ps : List ℕ} (hp : PrimeSupport ps) (hb : ∀ p ∈ ps, 5 ≤ p)
    (hCard : ps.toFinset.card = (strictSievePrimes ((n+1:ℕ):ℝ)).card) :
    (pairedJacobsthal (6*ps.prod):ℝ) ≤ (688/100:ℝ)*(n:ℝ)^5 ∧
      (twinJacobsthal (6*ps.prod):ℝ) ≤ (688/100:ℝ)*(n:ℝ)^5 := by
  have hn : n ≠ 0 := by
    intro h
    norm_num [h] at hl
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hn1009 : (1009:ℝ) ≤ (n:ℝ) :=
    (Real.log_le_log_iff (by norm_num) hn0).mp (log_1009_le_54.trans hl)
  refine wheel_bounds_of_right_neighborhood (F:=fun z => (688/100:ℝ)*z^5) (by fun_prop) ?_
  have hAbove : ∀ᶠ u : ℝ in 𝓝[>] (n:ℝ), (n:ℝ) < u := self_mem_nhdsWithin
  filter_upwards [hAbove,eventually_closed_prime_support n] with z hz he
  exact priority_two_fifth_54_ray_wheel (hn1009.trans hz.le) (hl.trans (Real.log_le_log hn0 hz.le))
    hp hb (by rw [he]; exact hCard)

theorem priority_two_fifth_54_primorial {n : ℕ} (hn : 3 ≤ n) (hl : 54 ≤ Real.log (n:ℝ)) :
    (pairedJacobsthal (primorial n):ℝ) ≤ (688/100:ℝ)*(n:ℝ)^5 ∧
      (twinJacobsthal (primorial n):ℝ) ≤ (688/100:ℝ)*(n:ℝ)^5 := by
  obtain ⟨hp,hb,hCard,he⟩ := closed_cutoff_support hn
  rw [he]
  exact priority_two_fifth_54_closed_wheel hl hp hb hCard

theorem priority_two_fifth_54_odd_window {a b r : ℕ} {z : ℝ}
    (ha : 1 ≤ a) (hz : 1009 ≤ z) (hl : 54 ≤ Real.log z)
    (hTop : ((b-1:ℕ):ℝ) < z^(r+1)) (hLen : (688/100:ℝ)*z^5+6 ≤ ((b-a-3:ℕ):ℝ)) :
    ∃ m : ℕ, a < m ∧ m+2 < b ∧ OddAlmostPrime r m ∧ OddAlmostPrime r (m+2) :=
  fifth_window_of_survivor_bound ha (by linarith) hTop hLen
    (priority_two_fifth_54_ray_count hz hl)

end
end TwinJacobsthal.Stage1

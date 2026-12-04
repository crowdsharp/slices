import TwinJacobsthal.Pass98FullSigned
import TwinJacobsthal.Pass97SignedMoment
open scoped BigOperators
open Goldbach Goldbach.ArithmeticSupports Goldbach.LogDP
namespace TwinJacobsthal.Pass98
noncomputable section
theorem exponential_from_mass {q : ℕ} (hq : 19 ≤ q) (X c K : ℝ) (hc : 0 ≤ c)
    (hK : (∑ p ∈ roughPrimes q, 2*Real.log p/p) ≤ K*Real.log q) :
    1-normalizedJ (roughPrimes q) ((q:ℝ)^X) ≤ Real.exp (K*(Real.exp c-1)-c*X) := by
  let L := Real.log (q:ℝ)
  have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0<q by omega)
  have hL : 0 < L := Real.log_pos (by exact_mod_cast (show 1<q by omega))
  have he : 0 ≤ Real.exp c-1 := sub_nonneg.mpr (Real.one_le_exp hc)
  have hsum : (∑ p ∈ roughPrimes q, 2/(p:ℝ)*(Real.exp ((c/L)*Real.log p)-1)) ≤
      (∑ p ∈ roughPrimes q, 2*Real.log p/p)*((Real.exp c-1)/L) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hpq,hp5,_⟩ := mem_roughPrimes.mp hp
    have hp0 : (0:ℝ) < p := by exact_mod_cast (show 0<p by omega)
    let u := Real.log p / L
    have hu : 0 ≤ u := div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1≤p by omega))) hL.le
    have hu' : u ≤ 1 := (div_le_one hL).mpr (Real.log_le_log hp0 (by exact_mod_cast hpq.le))
    have hv := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ c) (sub_nonneg.mpr hu') hu
      (show 1-u+u=1 by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hv
    have hlu : (c/L)*Real.log p = u*c := by dsimp [u]; ring
    rw [hlu]
    have h := mul_le_mul_of_nonneg_left (show Real.exp (u*c)-1 ≤ u*(Real.exp c-1) by linarith only [hv])
      (show 0 ≤ 2/(p:ℝ) from div_nonneg (by norm_num) hp0.le)
    exact h.trans_eq (by dsimp [u]; ring)
  have hmass := mul_le_mul_of_nonneg_right hK (div_nonneg he hL.le)
  have ht := Pass97.normalizedJ_exponential_tail (roughPrimes q)
    (fun p hp => by have := (mem_roughPrimes.mp hp).2.1; omega) _ (c/L)
    (Real.rpow_pos_of_pos hq0 X) (div_nonneg hc hL.le)
  apply ht.trans
  apply Real.exp_le_exp.mpr
  rw [Real.log_rpow hq0]
  change _ - c/L*(X*L) ≤ _
  rw [show c/L*(X*L) = c*X by field_simp; ring]
  have h := hsum.trans hmass
  change _ ≤ (K*L)*((Real.exp c-1)/L) at h
  rw [show (K*L)*((Real.exp c-1)/L) = K*(Real.exp c-1) by field_simp; ring] at h
  linarith only [h]

theorem signed_exponential_from_19 {q : ℕ} {X : ℝ} (hq : 19 ≤ q)
    (hlo : 1 ≤ X) (hhi : X ≤ 5) (c : ℝ) (hc : 0 ≤ c) :
    let K : ℝ := if q < 32 then 27/20 else if q < 1024 then 2-20/((q:ℝ)-7) else 2
    let err : ℝ := if q < 32 then 13/100 else 4/((q:ℝ)-7)
    let W := (q:ℝ)^X
    let B := roughPrimes (⌊W⌋₊+1) \ roughPrimes q
    1-Real.exp (K*(Real.exp c-1)-c*X)-err ≤ LogDP.sieveDensity (roughPrimes q) *
      ∑ D ∈ B.powerset.filter (fun D => D.card < 5),
        (-1 : ℝ)^D.card*(∏ p ∈ D, jWeight p)*J0Inclusive (W/(primeProduct D : ℝ)) := by
  dsimp only
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hW : (q:ℝ) ≤ (q:ℝ)^X := by
    simpa using Real.rpow_le_rpow_of_exponent_le hq1 hlo
  have hcut : (q:ℝ)^X ≤ (q:ℝ)^5 := by
    simpa only [← Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hq1 hhi
  by_cases h : q < 32
  · simp only [if_pos h]
    have hov := (abs_le.mp (overlap19 hq hW hcut)).2
    linarith only [hov,exponential_from_mass hq X c (27/20) hc (mass19 hq (by omega))]
  · simp only [if_neg h]
    by_cases h1 : q < 1024
    · simp only [if_pos h1]
      have hov := (abs_le.mp (Pass97.rough_overlap (by omega : 8≤q) hW hcut)).2
      linarith only [hov,exponential_from_mass hq X c _ hc (Pass98Core.small_mass (by omega) (by omega))]
    · simpa only [if_neg h1] using Pass97.signed_exponential_lower (by omega : 1024 ≤ q) hlo hhi c hc

end
end TwinJacobsthal.Pass98

import TwinJacobsthal.Pass97Signed
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open scoped BigOperators
open Goldbach Goldbach.ArithmeticSupports Goldbach.LogDP

namespace TwinJacobsthal.Pass97
noncomputable section

/-- Exponential moment bound for the mass of supports whose product exceeds W. -/
theorem normalizedJ_exponential_tail (P : Finset ℕ) (hP : ∀ p ∈ P, 3 ≤ p)
    (W t : ℝ) (hW : 0 < W) (ht : 0 ≤ t) :
    1 - normalizedJ P W ≤ Real.exp
      ((∑ p ∈ P, (2/(p:ℝ))*(Real.exp (t*Real.log p)-1)) - t*Real.log W) := by
  classical
  induction P using Finset.induction_on generalizing W with
  | empty =>
    by_cases hw : 1 ≤ W
    · simpa [normalizedJ, LogDP.sieveDensity, supportSum, hw] using
        (Real.exp_pos (-(t*Real.log W))).le
    · have hl := mul_nonpos_of_nonneg_of_nonpos ht (Real.log_nonpos hW.le (le_of_not_ge hw))
      simpa [normalizedJ, LogDP.sieveDensity, supportSum, hw] using
        (Real.one_le_exp (show 0 ≤ -(t * Real.log W) by linarith))
  | @insert p P hp ih =>
    let M := ∑ r ∈ P, 2/(r:ℝ)*(Real.exp (t*Real.log r)-1)
    let a := 2/(p:ℝ)
    let E := Real.exp (M-t*Real.log W)
    let F := Real.exp (t*Real.log p)
    have hp3 := hP p (Finset.mem_insert_self _ _)
    have hp0 : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
    have hP' : ∀ r ∈ P, 3 ≤ r := fun r hr => hP r (Finset.mem_insert_of_mem hr)
    have hA : 1-normalizedJ P W ≤ E := ih hP' _ hW
    have hB := ih hP' _ (div_pos hW hp0)
    change 1-normalizedJ P (W/p) ≤ Real.exp (M-t*Real.log (W/p)) at hB
    rw [Real.log_div hW.ne' hp0.ne', show M-t*(Real.log W-Real.log p) =
        (M-t*Real.log W)+t*Real.log p by ring,Real.exp_add] at hB
    change 1-normalizedJ P (W/p) ≤ E*F at hB
    have h := add_le_add (mul_le_mul_of_nonneg_left hA (density_factor_pos hp3).le)
      (mul_le_mul_of_nonneg_left hB (show 0 ≤ a from div_nonneg (by norm_num) hp0.le))
    have hj : normalizedJ (insert p P) W =
        (1-a)*normalizedJ P W + a*normalizedJ P (W/p) := by
      rw [normalizedJ_insert hp hp3]
      unfold normalizedJ a
      ring
    rw [hj, Finset.sum_insert hp]
    change 1-((1-a)*_+a*_) ≤ Real.exp (a*(F-1)+M-t*Real.log W)
    rw [show a*(F-1)+M-t*Real.log W = (M-t*Real.log W)+a*(F-1) by ring,Real.exp_add]
    change 1-((1-a)*_+a*_) ≤ E*Real.exp (a*(F-1))
    have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (a*(F-1))) (Real.exp_pos (M-t*Real.log W)).le
    change (1-a)*(1-normalizedJ P W)+a*(1-normalizedJ P (W/p)) ≤ (1-a)*E+a*(E*F) at h
    change E*(a*(F-1)+1) ≤ E*Real.exp (a*(F-1)) at h1
    linarith only [h,h1]

/-- Uniform exponential bound, with a free nonnegative tilt c. -/
theorem normalizedJ_rough_exponential {q : ℕ} (hq : 1024 ≤ q) (X c : ℝ) (hc : 0 ≤ c) :
    1-normalizedJ (roughPrimes q) ((q:ℝ)^X) ≤ Real.exp (2*(Real.exp c-1)-c*X) := by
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
  have hmass := mul_le_mul_of_nonneg_right (rough_log_mass hq) (div_nonneg he hL.le)
  have ht := normalizedJ_exponential_tail (roughPrimes q)
    (fun p hp => by have := (mem_roughPrimes.mp hp).2.1; omega) _ (c/L)
    (Real.rpow_pos_of_pos hq0 X) (div_nonneg hc hL.le)
  apply ht.trans
  apply Real.exp_le_exp.mpr
  rw [Real.log_rpow hq0]
  change _ - c/L*(X*L) ≤ _
  rw [show c/L*(X*L) = c*X by field_simp; ring]
  have h := hsum.trans hmass
  change _ ≤ (2*L-1/3)*((Real.exp c-1)/L) at h
  have hs : (2*L-1/3)*((Real.exp c-1)/L) ≤ 2*(Real.exp c-1) := by
    rw [← mul_div_assoc,div_le_iff₀ hL]
    nlinarith only [he]
  linarith only [h,hs]

theorem signed_exponential_lower {q : ℕ} {X : ℝ} (hq : 1024 ≤ q)
    (hlo : 1 ≤ X) (hhi : X ≤ 5) (c : ℝ) (hc : 0 ≤ c) :
    let W := (q:ℝ)^X
    let B := roughPrimes (⌊W⌋₊+1) \ roughPrimes q
    1-Real.exp (2*(Real.exp c-1)-c*X)-4/((q:ℝ)-7) ≤ LogDP.sieveDensity (roughPrimes q) *
      ∑ D ∈ B.powerset.filter (fun D => D.card < 5),
        (-1 : ℝ)^D.card*(∏ p ∈ D, jWeight p)*J0Inclusive (W/(primeProduct D : ℝ)) := by
  dsimp only
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hW : (q:ℝ) ≤ (q:ℝ)^X := by
    simpa using Real.rpow_le_rpow_of_exponent_le hq1 hlo
  have hcut : (q:ℝ)^X ≤ (q:ℝ)^5 := by
    simpa only [← Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hq1 hhi
  have h := (abs_le.mp (rough_overlap (by omega : 8 ≤ q) hW hcut)).2
  linarith only [h,normalizedJ_rough_exponential hq X c hc]

end
end TwinJacobsthal.Pass97

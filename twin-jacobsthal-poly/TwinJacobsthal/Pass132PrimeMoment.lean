import TwinJacobsthal.Pass132ExponentialMoment

namespace TwinJacobsthal.Pass132
open Goldbach.ArithmeticSupports Pass107
noncomputable section
set_option maxHeartbeats 3000000

def tilt : ℝ := 4 * Real.log 2

theorem tilt_nonneg : 0 ≤ tilt := by
  unfold tilt
  positivity

private theorem quarter_secant (n : ℕ) (hn : 0 < n) {t : ℝ}
    (ht : 0 ≤ t) (h : t ≤ (n:ℝ)/4) :
    Real.exp (tilt*t)-1 ≤ (((2:ℝ)^n-1)/((n:ℝ)/4))*t := by
  let b : ℝ := (n:ℝ)/4
  have hb : 0 < b := by dsimp [b]; positivity
  have hr : 0 ≤ t/b := div_nonneg ht hb.le
  have hs : t/b ≤ 1 := (div_le_one hb).mpr h
  have hc := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (tilt*b))
    (show 0 ≤ 1-t/b by linarith) hr (show (1-t/b)+t/b=1 by ring)
  have hx : (1-t/b)*0+(t/b)*(tilt*b)=tilt*t := by field_simp; ring
  have he : Real.exp (tilt*b) = (2:ℝ)^n := by
    rw [show tilt*b=(n:ℝ)*Real.log 2 by unfold tilt b; ring,
      Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ)<2)]
  simp only [smul_eq_mul,hx,Real.exp_zero,he,mul_one] at hc
  change Real.exp (tilt*t)-1 ≤ (((2:ℝ)^n-1)/b)*t
  calc
    _ ≤ (1-t/b)+(t/b)*(2:ℝ)^n-1 := sub_le_sub_right hc 1
    _ = _ := by ring

/-- Four secants for the exponential, expressed using cumulative bands. -/
theorem four_band_bound {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (tilt*t)-1 ≤
      (15*cut 1 t-(17/3)*cut (3/4) t-(10/3)*cut (1/2) t-2*cut (1/4) t)*t := by
  by_cases h₁ : t ≤ 1/4
  · have h := quarter_secant 1 (by decide) ht (by norm_num; exact h₁)
    simp only [cut,if_pos ht1,if_pos h₁,
      if_pos (show t≤1/2 by linarith),if_pos (show t≤3/4 by linarith)]
    norm_num at h ⊢
    linarith only [h]
  by_cases h₂ : t ≤ 1/2
  · have h := quarter_secant 2 (by decide) ht (by norm_num; linarith)
    simp only [cut,if_pos ht1,if_neg h₁,if_pos h₂,if_pos (show t≤3/4 by linarith)]
    norm_num at h ⊢
    linarith only [h]
  by_cases h₃ : t ≤ 3/4
  · have h := quarter_secant 3 (by decide) ht (by norm_num; exact h₃)
    simp only [cut,if_pos ht1,if_neg h₁,if_neg h₂,if_pos h₃]
    norm_num at h ⊢
    linarith only [h]
  have h := quarter_secant 4 (by decide) ht (by norm_num; exact ht1)
  simp only [cut,if_pos ht1,if_neg h₁,if_neg h₂,if_neg h₃]
  norm_num at h ⊢
  exact h

theorem prime_log_time_bounds {q : ℕ} (hq : 1 < (q:ℝ)) {p : ℕ}
    (hp : p ∈ roughPrimes q) : 0 ≤ logTime q p ∧ logTime q p ≤ 1 := by
  obtain ⟨hpq,hp5,_⟩ := mem_roughPrimes.mp hp
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hpq' : (p:ℝ) ≤ q := by exact_mod_cast hpq.le
  exact ⟨div_nonneg (Real.log_nonneg hp1) (Real.log_pos hq).le,
    (div_le_one (Real.log_pos hq)).mpr (Real.log_le_log (by linarith) hpq')⟩

theorem prime_prefix_enclosure {q : ℕ} (hq : Real.exp 6000 ≤ (q:ℝ))
    {v : ℝ} (hv : 0 ≤ v) (hv1 : v ≤ 1) :
    2*v-1/1000 ≤ prefixMean (roughPrimes q) (logTime q) v ∧
      prefixMean (roughPrimes q) (logTime q) v ≤ 2*v+1/1000 := by
  have hq1 : 1 < (q:ℝ) := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hlog : 6000 ≤ Real.log q := by
    simpa using Real.log_le_log (Real.exp_pos 6000) hq
  have h := prefix_error hq1 v
  simp only [clipped,max_eq_left hv,min_eq_right hv1] at h
  have h₁ : -(1/1000:ℝ) ≤ -(53/10)/Real.log q :=
    (le_div_iff₀ (Real.log_pos hq1)).mpr (by linarith)
  have h₂ : 6/Real.log q ≤ (1/1000:ℝ) :=
    (div_le_iff₀ (Real.log_pos hq1)).mpr (by linarith)
  exact ⟨by linarith only [h.1,h₁],by linarith only [h.2,h₂]⟩

theorem prime_exponential_sum {q : ℕ} (hq : Real.exp 6000 ≤ (q:ℝ)) :
    (∑ p ∈ roughPrimes q, (2/(p:ℝ))*(Real.exp (tilt*logTime q p)-1)) ≤ 69/4 := by
  let P := roughPrimes q
  let t := logTime q
  have hq1 : 1 < (q:ℝ) := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hm := fun (v : ℝ) (hv : 0 ≤ v) (hv1 : v ≤ 1) => prime_prefix_enclosure hq hv hv1
  have h₁ := (hm 1 (by norm_num) (by norm_num)).2
  have h₂ := (hm (3/4) (by norm_num) (by norm_num)).1
  have h₃ := (hm (1/2) (by norm_num) (by norm_num)).1
  have h₄ := (hm (1/4) (by norm_num) (by norm_num)).1
  calc
    _ ≤ ∑ p ∈ P, (2/(p:ℝ))*
        ((15*cut 1 (t p)-(17/3)*cut (3/4) (t p)-(10/3)*cut (1/2) (t p)-2*cut (1/4) (t p))*t p) := by
      apply Finset.sum_le_sum
      intro p hp
      have hb := prime_log_time_bounds hq1 hp
      exact mul_le_mul_of_nonneg_left (four_band_bound hb.1 hb.2) (by positivity)
    _ = 15*prefixMean P t 1-(17/3)*prefixMean P t (3/4)-
        (10/3)*prefixMean P t (1/2)-2*prefixMean P t (1/4) := by
      unfold prefixMean
      simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro p hp
      ring
    _ ≤ _ := by dsimp [P,t]; linarith only [h₁,h₂,h₃,h₄]

theorem arithmetic_tail_at_125_div_8 {q : ℕ} (hq : Real.exp 6000 ≤ (q:ℝ)) :
    1-Pass107.arithmetic q (125/8) ≤ 1/(2^37) := by
  have hq1 : 1 < (q:ℝ) := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hp : ∀ p ∈ roughPrimes q, 3 ≤ p := by
    intro p hp
    have := (mem_roughPrimes.mp hp).2.1
    omega
  have h := exponential_tail hp (logTime q) (fun p hp => (prime_log_time_bounds hq1 hp).1)
    tilt_nonneg (125/8)
  rw [show cdf (roughPrimes q) (logTime q) (125/8)=Pass107.arithmetic q (125/8) from
    cdf_eq_normalized hp hq1 _] at h
  apply h.trans
  have hm := prime_exponential_sum hq
  have hl := Real.log_two_gt_d9
  calc
    _ ≤ Real.exp (-(37*Real.log 2)) := by
      apply Real.exp_le_exp.mpr
      simp only [tilt] at hm ⊢
      linarith only [hm,hl]
    _ = _ := by
      rw [Real.exp_neg,show (37:ℝ)=(37:ℕ) by norm_num,Real.exp_nat_mul,
        Real.exp_log (by norm_num : (0:ℝ)<2),one_div]

end
end TwinJacobsthal.Pass132

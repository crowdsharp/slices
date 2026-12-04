import TwinJacobsthal.Pass110Chain
import TwinJacobsthal.Pass110Loss

set_option maxHeartbeats 2000000
namespace TwinJacobsthal.Pass110
open Goldbach Goldbach.LogDP Goldbach.ArithmeticSupports
noncomputable section

theorem density_telescoping (Q : Finset ℕ) :
    LogDP.sieveDensity Q + ∑ p ∈ Q, (2/(p:ℝ))*LogDP.sieveDensity (before Q p) = 1 := by
  induction Q using Finset.induction_on_max with
  | h0 => simp [LogDP.sieveDensity]
  | step p Q hmax ih =>
    have hp : p ∉ Q := fun h => Nat.lt_irrefl _ (hmax p h)
    rw [sieveDensity_insert hp,
      sum_before_insert (fun S r => (2/(r:ℝ))*LogDP.sieveDensity S) hmax]
    linarith only [ih]

theorem before_rough {n p : ℕ} (hp : p ∈ roughPrimes n) :
    before (roughPrimes n) p = roughPrimes p := by
  have hpn := (mem_roughPrimes.mp hp).1
  ext r
  simp only [before, Finset.mem_filter, mem_roughPrimes]
  constructor
  · intro h
    exact ⟨h.2, h.1.2⟩
  · intro h
    exact ⟨⟨h.1.trans hpn, h.2⟩, h.1⟩

/-- The strict Selberg divisor cutoff at W+1 contains the inclusive
normalized-J cutoff at W. This keeps the two conventions explicit. -/
theorem supportSum_le_selberg {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 5 ≤ p) (W : ℝ) :
    supportSum Q jWeight W ≤ (selbergG2 Q (W+1):ℝ) := by
  unfold supportSum selbergG2 selbergMass selbergDivisorFamily
  simp only [Rat.cast_sum, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro d hd
  have hm : (selbergPrimeMass d:ℝ) = ∏ p ∈ d, jWeight p := by
    simp [selbergPrimeMass, jWeight]
  have hnon : 0 ≤ ∏ p ∈ d, jWeight p := Finset.prod_nonneg (fun p hp =>
    jWeight_nonneg (by have := hQ p (Finset.mem_powerset.mp hd hp); omega))
  simp only [Nat.cast_prod]
  split_ifs <;> simp only [hm, Rat.cast_zero] <;> linarith

theorem normalizedJ_top_pos {z : ℝ} (hz : 19 ≤ z) {p : ℕ}
    (hp : p ∈ roughPrimes ⌈z⌉₊) : 0 < normalizedJ (roughPrimes p) (z^11) := by
  have h := mem_roughPrimes.mp hp
  have hpr : (1:ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hpz : (p:ℝ) < z := Nat.lt_ceil.mp h.1
  have lp := Real.log_pos hpr
  have ha : 1 ≤ Real.log z / Real.log p :=
    (one_le_div lp).mpr (Real.log_le_log (by linarith) hpz.le)
  have ht := (Pass108.top_boundary hpr
    (show 11 ≤ 11*(Real.log z/Real.log p) by linarith)).1
  unfold Pass107.arithmetic at ht
  rw [level_eq hpr (by linarith : 0 < z)] at ht
  linarith only [ht]

theorem reciprocal_selberg_le {z : ℝ} (hz : 19 ≤ z) {p : ℕ}
    (hp : p ∈ roughPrimes ⌈z⌉₊) :
    1/(selbergG2 (roughPrimes p) (z^11+1):ℝ) ≤
      sieveV p / normalizedJ (roughPrimes p) (z^11) := by
  have hQ : ∀ r ∈ roughPrimes p, 5 ≤ r := fun r hr => (mem_roughPrimes.mp hr).2.1
  have hv : 0 < LogDP.sieveDensity (roughPrimes p) :=
    LogDP.sieveDensity_pos (fun r hr => by have := hQ r hr; omega)
  have hj := normalizedJ_top_pos hz hp
  have hs := supportSum_le_selberg hQ (z^11)
  have hg : 0 < (selbergG2 (roughPrimes p) (z^11+1):ℝ) := by
    have hx : 1 < z^11+1 := by
      have hpow : 0 < z^11 := pow_pos (by linarith) _
      linarith only [hpow]
    exact_mod_cast selbergG2_pos hQ hx
  have hd : LogDP.sieveDensity (roughPrimes p) = sieveV p := Pass101.density_eq_V p
  apply (div_le_div_iff₀ hg hj).mpr
  rw [one_mul, ← hd]
  exact mul_le_mul_of_nonneg_left hs hv.le

/-- All primes below the real cutoff are included in this main-term bound. -/
theorem upperMass_main_lower {z : ℝ} (hz : 19 ≤ z) :
    sieveV z * (1-topLoss z) ≤ 1-(upperMass (roughPrimes ⌈z⌉₊) (z^11+1):ℝ) := by
  have ht := density_telescoping (roughPrimes ⌈z⌉₊)
  rw [density_at_ceil] at ht
  have hb : (upperMass (roughPrimes ⌈z⌉₊) (z^11+1):ℝ) ≤
      ∑ p ∈ roughPrimes ⌈z⌉₊, (2/(p:ℝ))*(sieveV p/normalizedJ (roughPrimes p) (z^11)) := by
    unfold upperMass
    push_cast
    apply Finset.sum_le_sum
    intro p hp
    rw [before_rough hp]
    exact mul_le_mul_of_nonneg_left (reciprocal_selberg_le hz hp) (by positivity)
  have he : (∑ p ∈ roughPrimes ⌈z⌉₊, (2/(p:ℝ))*(sieveV p/normalizedJ (roughPrimes p) (z^11))) =
      (∑ p ∈ roughPrimes ⌈z⌉₊, (2/(p:ℝ))*LogDP.sieveDensity (before (roughPrimes ⌈z⌉₊) p)) +
        sieveV z * topLoss z := by
    unfold topLoss
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    rw [before_rough hp, Pass101.density_eq_V]
    have hp0 : (p:ℝ) ≠ 0 := by
      exact_mod_cast (show p ≠ 0 by have := (mem_roughPrimes.mp hp).2.1; omega)
    field_simp [(sieveV_pos z).ne', (normalizedJ_top_pos hz hp).ne', hp0]
    ring
  rw [he] at hb
  linarith only [ht,hb]

/-- Explicit interval count with the verified loss coefficient. The finite
Selberg remainder is retained, rather than assumed to be small. -/
theorem survivor_lower_top {z : ℝ} (hz : 19 ≤ z) (A : ℕ → Finset ℕ)
    (hc : ∀ p ∈ roughPrimes ⌈z⌉₊, ∀ a ∈ A p, a < p)
    (hcard : ∀ p ∈ roughPrimes ⌈z⌉₊, (A p).card = 2) (L : ℕ) :
    (L:ℝ) * sieveV z * (999921/1000000) -
      (upperRemainder (roughPrimes ⌈z⌉₊) (z^11+1):ℝ) ≤
      (((Finset.range L).filter fun t => ∀ p ∈ roughPrimes ⌈z⌉₊, t%p ∉ A p).card:ℝ) := by
  have hQ : ∀ p ∈ roughPrimes ⌈z⌉₊, 5 ≤ p := fun p hp => (mem_roughPrimes.mp hp).2.1
  have hx : 1 < z^11+1 := by
    have hpow : 0 < z^11 := pow_pos (by linarith) _
    linarith only [hpow]
  have hcount := lower_interval (roughPrimes ⌈z⌉₊)
    (fun p hp => (mem_roughPrimes.mp hp).2.2) hQ hx A hc hcard L
  have hcountR : (L:ℝ)*(1-(upperMass (roughPrimes ⌈z⌉₊) (z^11+1):ℝ))-
      (upperRemainder (roughPrimes ⌈z⌉₊) (z^11+1):ℝ) ≤
      (((Finset.range L).filter fun t => ∀ p ∈ roughPrimes ⌈z⌉₊, t%p ∉ A p).card:ℝ) := by
    exact_mod_cast hcount
  have hc1 := mul_le_mul_of_nonneg_left (top_baseline_loss hz) (sieveV_pos z).le
  have hc2 := upperMass_main_lower hz
  have hm : sieveV z*(999921/1000000) ≤ 1-(upperMass (roughPrimes ⌈z⌉₊) (z^11+1):ℝ) := by
    linarith only [hc1,hc2]
  have hmul := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg L : (0:ℝ) ≤ L)
  linarith only [hcountR,hmul]

end
end TwinJacobsthal.Pass110

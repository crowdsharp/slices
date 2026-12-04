import TwinJacobsthal.Pass110Normalization

set_option maxHeartbeats 2000000
namespace TwinJacobsthal.Pass111
open TwinJacobsthal.Pass110
open Goldbach Goldbach.LogDP Goldbach.ArithmeticSupports
noncomputable section

def lossAt (z W : ℝ) : ℝ :=
  ∑ p ∈ roughPrimes ⌈z⌉₊, (2/(p:ℝ))*(sieveV p/sieveV z)*
    (1/normalizedJ (roughPrimes p) W-1)

theorem reciprocal_selberg_at {W : ℝ} (hW : 0 < W) {p : ℕ}
    (hj : 0 < normalizedJ (roughPrimes p) W) :
    1/(selbergG2 (roughPrimes p) (W+1):ℝ) ≤ sieveV p/normalizedJ (roughPrimes p) W := by
  have hQ : ∀ r ∈ roughPrimes p, 5 ≤ r := fun r hr => (mem_roughPrimes.mp hr).2.1
  have hv := LogDP.sieveDensity_pos (fun r hr => by have := hQ r hr; omega)
  have hs := supportSum_le_selberg hQ W
  have hg : (0:ℝ) < selbergG2 (roughPrimes p) (W+1) := by
    exact_mod_cast selbergG2_pos hQ (show 1 < W+1 by linarith)
  apply (div_le_div_iff₀ hg hj).mpr
  rw [one_mul, ← Pass101.density_eq_V p]
  exact mul_le_mul_of_nonneg_left hs hv.le

theorem upperMass_lower_at {z W : ℝ} (hW : 0 < W)
    (hJ : ∀ p ∈ roughPrimes ⌈z⌉₊, 0 < normalizedJ (roughPrimes p) W) :
    sieveV z*(1-lossAt z W) ≤ 1-(upperMass (roughPrimes ⌈z⌉₊) (W+1):ℝ) := by
  have ht := density_telescoping (roughPrimes ⌈z⌉₊)
  rw [density_at_ceil] at ht
  have hb : (upperMass (roughPrimes ⌈z⌉₊) (W+1):ℝ) ≤
      ∑ p ∈ roughPrimes ⌈z⌉₊, (2/(p:ℝ))*(sieveV p/normalizedJ (roughPrimes p) W) := by
    unfold upperMass
    push_cast
    apply Finset.sum_le_sum
    intro p hp
    rw [before_rough hp]
    exact mul_le_mul_of_nonneg_left (reciprocal_selberg_at hW (hJ p hp)) (by positivity)
  have he : (∑ p ∈ roughPrimes ⌈z⌉₊, (2/(p:ℝ))*(sieveV p/normalizedJ (roughPrimes p) W)) =
      (∑ p ∈ roughPrimes ⌈z⌉₊, (2/(p:ℝ))*LogDP.sieveDensity (before (roughPrimes ⌈z⌉₊) p)) +
        sieveV z*lossAt z W := by
    unfold lossAt
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    rw [before_rough hp, Pass101.density_eq_V]
    have hp0 : (p:ℝ) ≠ 0 := by
      exact_mod_cast (show p ≠ 0 by have := (mem_roughPrimes.mp hp).2.1; omega)
    field_simp [(sieveV_pos z).ne',(hJ p hp).ne',hp0]
    ring
  rw [he] at hb
  linarith only [ht,hb]

theorem survivor_lower_at {z W b : ℝ} (hW : 0 < W)
    (hJ : ∀ p ∈ roughPrimes ⌈z⌉₊, 0 < normalizedJ (roughPrimes p) W)
    (hloss : lossAt z W ≤ b) (A : ℕ → Finset ℕ)
    (hc : ∀ p ∈ roughPrimes ⌈z⌉₊, ∀ a ∈ A p, a < p)
    (hcard : ∀ p ∈ roughPrimes ⌈z⌉₊, (A p).card = 2) (L : ℕ) :
    (L:ℝ)*sieveV z*(1-b)-(upperRemainder (roughPrimes ⌈z⌉₊) (W+1):ℝ) ≤
      (((Finset.range L).filter fun t => ∀ p ∈ roughPrimes ⌈z⌉₊, t%p ∉ A p).card:ℝ) := by
  have hQ : ∀ p ∈ roughPrimes ⌈z⌉₊, 5 ≤ p := fun p hp => (mem_roughPrimes.mp hp).2.1
  have hcount := lower_interval (roughPrimes ⌈z⌉₊)
    (fun p hp => (mem_roughPrimes.mp hp).2.2) hQ (show 1 < W+1 by linarith) A hc hcard L
  have hcountR : (L:ℝ)*(1-(upperMass (roughPrimes ⌈z⌉₊) (W+1):ℝ))-
      (upperRemainder (roughPrimes ⌈z⌉₊) (W+1):ℝ) ≤
      (((Finset.range L).filter fun t => ∀ p ∈ roughPrimes ⌈z⌉₊, t%p ∉ A p).card:ℝ) := by
    exact_mod_cast hcount
  have h1 := mul_le_mul_of_nonneg_left hloss (sieveV_pos z).le
  have h2 := upperMass_lower_at hW hJ
  have hm : sieveV z*(1-b) ≤ 1-(upperMass (roughPrimes ⌈z⌉₊) (W+1):ℝ) := by
    linarith only [h1,h2]
  have hmul := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg L : (0:ℝ) ≤ L)
  linarith only [hcountR,hmul]

end
end TwinJacobsthal.Pass111

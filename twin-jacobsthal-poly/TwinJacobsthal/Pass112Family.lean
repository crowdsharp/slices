import TwinJacobsthal.Pass112Loss
import TwinJacobsthal.Pass111Five

set_option maxHeartbeats 2000000
namespace TwinJacobsthal.Pass112
open TwinJacobsthal.Pass110 TwinJacobsthal.Pass111
open Goldbach.ArithmeticSupports
noncomputable section

def mainCoefficient (k : ℝ) : ℝ :=
  1-(153/50)*(8/(cubicDenominator k-8))

theorem mainCoefficient_pos {k : ℝ} (hd : 812/25 < cubicDenominator k) :
    0 < mainCoefficient k := by
  have hp : 0 < cubicDenominator k-8 := by linarith
  unfold mainCoefficient
  rw [show (153/50:ℝ)*(8/(cubicDenominator k-8)) = (612/25)/(cubicDenominator k-8) by ring]
  exact sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith))

def remainderEnvelope (z k : ℝ) : ℝ :=
  (z-2)*(z^k+1)^2*(1/sieveV z-1)

theorem remainder_bound {z k : ℝ} (hz : 19 ≤ z) :
    (upperRemainder (roughPrimes ⌈z⌉₊) (z^k+1):ℝ) ≤ remainderEnvelope z k := by
  have hx : 1 < z^k+1 := by
    have hpow := Real.rpow_pos_of_pos (show 0 < z by linarith) k
    linarith only [hpow]
  have h := upperRemainder_bound (roughPrimes ⌈z⌉₊)
    (fun p hp => (mem_roughPrimes.mp hp).2.1) hx
    (fun p hp => Nat.lt_ceil.mp (mem_roughPrimes.mp hp).1)
  simpa only [density_at_ceil,remainderEnvelope] using h

theorem survivor_lower {z k : ℝ} (hz : 19 ≤ z)
    (hk : 3 ≤ k) (hd : 8 < cubicDenominator k) (A : ℕ → Finset ℕ)
    (hc : ∀ p ∈ roughPrimes ⌈z⌉₊, ∀ a ∈ A p, a < p)
    (hcard : ∀ p ∈ roughPrimes ⌈z⌉₊, (A p).card = 2) (L : ℕ) :
    (L:ℝ)*sieveV z*mainCoefficient k-remainderEnvelope z k ≤
      (((Finset.range L).filter fun t => ∀ p ∈ roughPrimes ⌈z⌉₊, t%p ∉ A p).card:ℝ) := by
  have h := survivor_lower_at (z:=z) (W:=z^k)
    (Real.rpow_pos_of_pos (by linarith) k)
    (fun p hp => normalizedJ_at_pos hz hk hd hp) (baseline_loss_at hz hk hd) A hc hcard L
  have hr := remainder_bound (k:=k) hz
  change (L:ℝ)*sieveV z*mainCoefficient k-_ ≤ _ at h
  linarith only [h,hr]

def lengthBudget (z k : ℝ) : ℝ :=
  (1/(4*mainCoefficient k))*(z-2)*(z^k+1)^2*(Real.log z)^4

theorem normalized_remainder_bound {z k : ℝ} (hz : 19 ≤ z)
    (hd : 812/25 < cubicDenominator k) :
    remainderEnvelope z k/(sieveV z*mainCoefficient k) ≤ lengthBudget z k := by
  have h := normalized_density_budget (K:=(z-2)*(z^k+1)^2) hz
    (mul_nonneg (by linarith) (sq_nonneg _)) (mainCoefficient_pos hd)
  have he : (z-2)*(z^k+1)^2*(Real.log z)^4/(4*mainCoefficient k) = lengthBudget z k := by
    unfold lengthBudget
    ring
  rw [he] at h
  exact h

def explicitLength (z k : ℝ) : ℕ := ⌊lengthBudget z k⌋₊+1

theorem exists_survivor {z k : ℝ} (hz : 19 ≤ z)
    (hk : 3 ≤ k) (hd : 812/25 < cubicDenominator k) (A : ℕ → Finset ℕ)
    (hc : ∀ p ∈ roughPrimes ⌈z⌉₊, ∀ a ∈ A p, a < p)
    (hcard : ∀ p ∈ roughPrimes ⌈z⌉₊, (A p).card = 2) :
    ∃ t < explicitLength z k, ∀ p ∈ roughPrimes ⌈z⌉₊, t%p ∉ A p := by
  have hcoeff := mul_pos (sieveV_pos z) (mainCoefficient_pos hd)
  have hfloor : lengthBudget z k < (explicitLength z k:ℝ) := by
    simpa only [explicitLength,Nat.cast_add,Nat.cast_one] using
      Nat.lt_floor_add_one (lengthBudget z k)
  have hbudget := (div_lt_iff₀ hcoeff).mp ((normalized_remainder_bound hz hd).trans_lt hfloor)
  have hcount := survivor_lower hz hk (by linarith) A hc hcard (explicitLength z k)
  have hpos : 0 < ((Finset.range (explicitLength z k)).filter fun t =>
      ∀ p ∈ roughPrimes ⌈z⌉₊, t%p ∉ A p).card := by
    have hposR : (0:ℝ) < (((Finset.range (explicitLength z k)).filter fun t =>
        ∀ p ∈ roughPrimes ⌈z⌉₊, t%p ∉ A p).card:ℝ) := by
      linarith only [hbudget,hcount]
    exact_mod_cast hposR
  obtain ⟨t,ht⟩ := Finset.card_pos.mp hpos
  have ht' := Finset.mem_filter.mp ht
  exact ⟨t,Finset.mem_range.mp ht'.1,ht'.2⟩

end
end TwinJacobsthal.Pass112

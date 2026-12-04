import TwinJacobsthal.Pass110Normalization

set_option maxHeartbeats 1000000
namespace TwinJacobsthal.Pass110
open Goldbach.ArithmeticSupports
noncomputable section

/-- Positivity of the verified count forces an actual surviving integer. -/
theorem exists_survivor_top {z : ℝ} (hz : 19 ≤ z) (A : ℕ → Finset ℕ)
    (hc : ∀ p ∈ roughPrimes ⌈z⌉₊, ∀ a ∈ A p, a < p)
    (hcard : ∀ p ∈ roughPrimes ⌈z⌉₊, (A p).card = 2) (L : ℕ)
    (hbudget : (upperRemainder (roughPrimes ⌈z⌉₊) (z^11+1):ℝ) <
      (L:ℝ)*sieveV z*(999921/1000000)) :
    ∃ t < L, ∀ p ∈ roughPrimes ⌈z⌉₊, t%p ∉ A p := by
  have hcount := survivor_lower_top hz A hc hcard L
  have hpos : 0 < ((Finset.range L).filter fun t =>
      ∀ p ∈ roughPrimes ⌈z⌉₊, t%p ∉ A p).card := by
    have hposR : (0:ℝ) < (((Finset.range L).filter fun t =>
        ∀ p ∈ roughPrimes ⌈z⌉₊, t%p ∉ A p).card:ℝ) := by
      linarith only [hcount,hbudget]
    exact_mod_cast hposR
  obtain ⟨t,ht⟩ := Finset.card_pos.mp hpos
  have ht' := Finset.mem_filter.mp ht
  exact ⟨t,Finset.mem_range.mp ht'.1,ht'.2⟩

/-- A finite explicit length. No unproved estimate on the remainder is used. -/
def certifiedLength (z : ℝ) : ℕ :=
  ⌊(upperRemainder (roughPrimes ⌈z⌉₊) (z^11+1):ℝ) /
    (sieveV z*(999921/1000000))⌋₊ + 1

theorem exists_survivor_certifiedLength {z : ℝ} (hz : 19 ≤ z)
    (A : ℕ → Finset ℕ)
    (hc : ∀ p ∈ roughPrimes ⌈z⌉₊, ∀ a ∈ A p, a < p)
    (hcard : ∀ p ∈ roughPrimes ⌈z⌉₊, (A p).card = 2) :
    ∃ t < certifiedLength z, ∀ p ∈ roughPrimes ⌈z⌉₊, t%p ∉ A p := by
  apply exists_survivor_top hz A hc hcard
  have hcoeff : 0 < sieveV z*(999921/1000000) :=
    mul_pos (sieveV_pos z) (by norm_num)
  have hfloor := Nat.lt_floor_add_one
    ((upperRemainder (roughPrimes ⌈z⌉₊) (z^11+1):ℝ) /
      (sieveV z*(999921/1000000)))
  have hlen : (upperRemainder (roughPrimes ⌈z⌉₊) (z^11+1):ℝ) /
      (sieveV z*(999921/1000000)) < (certifiedLength z:ℝ) := by
    simpa only [certifiedLength,Nat.cast_add,Nat.cast_one] using hfloor
  have h := (div_lt_iff₀ hcoeff).mp hlen
  simpa only [mul_assoc] using h

end
end TwinJacobsthal.Pass110

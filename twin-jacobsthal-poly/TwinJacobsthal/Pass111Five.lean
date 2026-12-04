import TwinJacobsthal.Pass111FiveLoss
import TwinJacobsthal.Pass111Explicit

set_option maxHeartbeats 2000000
namespace TwinJacobsthal.Pass111
open TwinJacobsthal.Pass110
open Goldbach.ArithmeticSupports
noncomputable section

def fiveRemainderEnvelope (z : ℝ) : ℝ :=
  (z-2)*(z^5+1)^2*(1/sieveV z-1)

theorem five_remainder_bound {z : ℝ} (hz : 19 ≤ z) :
    (upperRemainder (roughPrimes ⌈z⌉₊) (z^5+1):ℝ) ≤ fiveRemainderEnvelope z := by
  have hx : 1 < z^5+1 := by
    have hpow : 0 < z^5 := pow_pos (by linarith) _
    linarith only [hpow]
  have h := upperRemainder_bound (roughPrimes ⌈z⌉₊)
    (fun p hp => (mem_roughPrimes.mp hp).2.1) hx
    (fun p hp => Nat.lt_ceil.mp (mem_roughPrimes.mp hp).1)
  simpa only [density_at_ceil,fiveRemainderEnvelope] using h

/-- The main term is positive at z^5, with the actual finite remainder. -/
theorem survivor_lower_five {z : ℝ} (hz : 19 ≤ z) (A : ℕ → Finset ℕ)
    (hc : ∀ p ∈ roughPrimes ⌈z⌉₊, ∀ a ∈ A p, a < p)
    (hcard : ∀ p ∈ roughPrimes ⌈z⌉₊, (A p).card = 2) (L : ℕ) :
    (L:ℝ)*sieveV z*(172/325)-(upperRemainder (roughPrimes ⌈z⌉₊) (z^5+1):ℝ) ≤
      (((Finset.range L).filter fun t => ∀ p ∈ roughPrimes ⌈z⌉₊, t%p ∉ A p).card:ℝ) := by
  have h := survivor_lower_at (z:=z) (W:=z^5) (b:=153/325)
    (pow_pos (by linarith) _) (fun p hp => normalizedJ_five_pos hz hp)
    (five_baseline_loss hz) A hc hcard L
  rw [show (1:ℝ)-153/325=172/325 by norm_num] at h
  exact h

theorem survivor_lower_five_envelope {z : ℝ} (hz : 19 ≤ z) (A : ℕ → Finset ℕ)
    (hc : ∀ p ∈ roughPrimes ⌈z⌉₊, ∀ a ∈ A p, a < p)
    (hcard : ∀ p ∈ roughPrimes ⌈z⌉₊, (A p).card = 2) (L : ℕ) :
    (L:ℝ)*sieveV z*(172/325)-fiveRemainderEnvelope z ≤
      (((Finset.range L).filter fun t => ∀ p ∈ roughPrimes ⌈z⌉₊, t%p ∉ A p).card:ℝ) := by
  have hcount := survivor_lower_five hz A hc hcard L
  have hr := five_remainder_bound hz
  linarith only [hcount,hr]

/-- Generic conversion from a positive main coefficient to a logarithmic
length budget, using the verified V(z) log(z)^2 >= 2. -/
theorem normalized_density_budget {z K c : ℝ} (hz : 19 ≤ z)
    (hK : 0 ≤ K) (hc : 0 < c) :
    K*(1/sieveV z-1)/(sieveV z*c) ≤ K*(Real.log z)^4/(4*c) := by
  let a := 1/sieveV z
  have ha : 0 ≤ a := div_nonneg (by norm_num) (sieveV_pos z).le
  have hs := pow_le_pow_left₀ ha (reciprocal_V_upper hz) 2
  change a^2 ≤ ((Real.log z)^2/2)^2 at hs
  have hs' : a^2 ≤ (Real.log z)^4/4 := by nlinarith only [hs]
  have h1 := mul_le_mul_of_nonneg_left hs' hK
  have h2 := mul_nonneg hK ha
  have he : K*(1/sieveV z-1)/(sieveV z*c) = K*(a^2-a)/c := by
    dsimp [a]
    field_simp [(sieveV_pos z).ne',hc.ne']
    ring
  rw [he,show K*(Real.log z)^4/(4*c)=(K*(Real.log z)^4/4)/c by ring]
  apply div_le_div_of_nonneg_right _ hc.le
  nlinarith only [h1,h2]

def fiveLengthBudget (z : ℝ) : ℝ :=
  (325/688)*(z-2)*(z^5+1)^2*(Real.log z)^4

theorem five_normalized_remainder_bound {z : ℝ} (hz : 19 ≤ z) :
    fiveRemainderEnvelope z/(sieveV z*(172/325)) ≤ fiveLengthBudget z := by
  have h := normalized_density_budget (K:=(z-2)*(z^5+1)^2) hz
    (mul_nonneg (by linarith) (sq_nonneg _)) (by norm_num : (0:ℝ) < 172/325)
  have he : (z-2)*(z^5+1)^2*(Real.log z)^4/(4*(172/325)) = fiveLengthBudget z := by
    unfold fiveLengthBudget
    ring
  rw [he] at h
  exact h

def explicitLengthFive (z : ℝ) : ℕ := ⌊fiveLengthBudget z⌋₊+1

/-- An unconditional survivor guarantee whose closed budget grows as
z^11 log(z)^4. No bound on a finite remainder is left as a hypothesis. -/
theorem exists_survivor_explicitLengthFive {z : ℝ} (hz : 19 ≤ z)
    (A : ℕ → Finset ℕ)
    (hc : ∀ p ∈ roughPrimes ⌈z⌉₊, ∀ a ∈ A p, a < p)
    (hcard : ∀ p ∈ roughPrimes ⌈z⌉₊, (A p).card = 2) :
    ∃ t < explicitLengthFive z, ∀ p ∈ roughPrimes ⌈z⌉₊, t%p ∉ A p := by
  have hcoeff : 0 < sieveV z*(172/325) := mul_pos (sieveV_pos z) (by norm_num)
  have hfloor : fiveLengthBudget z < (explicitLengthFive z:ℝ) := by
    simpa only [explicitLengthFive,Nat.cast_add,Nat.cast_one] using
      Nat.lt_floor_add_one (fiveLengthBudget z)
  have hbudget := (div_lt_iff₀ hcoeff).mp ((five_normalized_remainder_bound hz).trans_lt hfloor)
  have hcount := survivor_lower_five_envelope hz A hc hcard (explicitLengthFive z)
  have hpos : 0 < ((Finset.range (explicitLengthFive z)).filter fun t =>
      ∀ p ∈ roughPrimes ⌈z⌉₊, t%p ∉ A p).card := by
    have hposR : (0:ℝ) < (((Finset.range (explicitLengthFive z)).filter fun t =>
        ∀ p ∈ roughPrimes ⌈z⌉₊, t%p ∉ A p).card:ℝ) := by
      linarith only [hbudget,hcount]
    exact_mod_cast hposR
  obtain ⟨t,ht⟩ := Finset.card_pos.mp hpos
  have ht' := Finset.mem_filter.mp ht
  exact ⟨t,Finset.mem_range.mp ht'.1,ht'.2⟩

end
end TwinJacobsthal.Pass111

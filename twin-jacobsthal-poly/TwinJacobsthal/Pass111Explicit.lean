import TwinJacobsthal.Pass111Remainder
import TwinJacobsthal.Pass110Survivor

set_option maxHeartbeats 2000000
namespace TwinJacobsthal.Pass111
open TwinJacobsthal.Pass110
open Goldbach.ArithmeticSupports
noncomputable section

def remainderEnvelope (z : ℝ) : ℝ :=
  (z-2)*(z^11+1)^2*(1/sieveV z-1)

theorem survivor_lower_envelope {z : ℝ} (hz : 19 ≤ z)
    (A : ℕ → Finset ℕ)
    (hc : ∀ p ∈ roughPrimes ⌈z⌉₊, ∀ a ∈ A p, a < p)
    (hcard : ∀ p ∈ roughPrimes ⌈z⌉₊, (A p).card = 2) (L : ℕ) :
    (L:ℝ)*sieveV z*(999921/1000000)-remainderEnvelope z ≤
      (((Finset.range L).filter fun t => ∀ p ∈ roughPrimes ⌈z⌉₊, t%p ∉ A p).card:ℝ) := by
  have hc0 := survivor_lower_top hz A hc hcard L
  have hr := top_remainder_bound hz
  unfold remainderEnvelope
  linarith only [hc0,hr]

theorem reciprocal_V_upper {z : ℝ} (hz : 19 ≤ z) :
    1/sieveV z ≤ (Real.log z)^2/2 := by
  have hb := (Pass100.lower_both_global hz).1
  apply (div_le_iff₀ (sieveV_pos z)).mpr
  linarith only [hb]

/-- A coarse closed expression, retaining the sharper finite envelope as a
separate theorem. This is not the manuscript's target power bound. -/
def lengthBudget (z : ℝ) : ℝ :=
  (25002/100000)*(z-2)*(z^11+1)^2*(Real.log z)^4

theorem remainder_normalized_le_budget {z : ℝ} (hz : 19 ≤ z) :
    remainderEnvelope z / (sieveV z*(999921/1000000)) ≤ lengthBudget z := by
  let K := (z-2)*(z^11+1)^2
  let a := 1/sieveV z
  have hK : 0 ≤ K := mul_nonneg (by linarith) (sq_nonneg _)
  have ha : 0 ≤ a := by
    dsimp [a]
    exact div_nonneg (by norm_num) (sieveV_pos z).le
  have hs := pow_le_pow_left₀ ha (reciprocal_V_upper hz) 2
  change a^2 ≤ ((Real.log z)^2/2)^2 at hs
  have hs' : a^2 ≤ (Real.log z)^4/4 := by nlinarith only [hs]
  have h1 := mul_le_mul_of_nonneg_left hs' hK
  have h2 := mul_le_mul_of_nonneg_right
    (show (1/4:ℝ) ≤ (25002/100000)*(999921/1000000) by norm_num)
    (mul_nonneg hK (pow_nonneg (Real.log_nonneg (by linarith : 1 ≤ z)) 4))
  have h3 := mul_nonneg hK ha
  have he : remainderEnvelope z / (sieveV z*(999921/1000000)) =
      K*(a^2-a)/(999921/1000000) := by
    dsimp [remainderEnvelope,K,a]
    field_simp [(sieveV_pos z).ne']
    ring
  rw [he]
  unfold lengthBudget
  suffices H : K*(a^2-a)/(999921/1000000) ≤ (25002/100000)*K*(Real.log z)^4 by
    simpa only [K,mul_assoc] using H
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 999921/1000000)).mpr
  nlinarith only [h1,h2,h3]

def explicitLength (z : ℝ) : ℕ := ⌊lengthBudget z⌋₊+1

/-- Every prescribed two-residue system below z has a survivor before this
closed, unconditional length bound. -/
theorem exists_survivor_explicitLength {z : ℝ} (hz : 19 ≤ z)
    (A : ℕ → Finset ℕ)
    (hc : ∀ p ∈ roughPrimes ⌈z⌉₊, ∀ a ∈ A p, a < p)
    (hcard : ∀ p ∈ roughPrimes ⌈z⌉₊, (A p).card = 2) :
    ∃ t < explicitLength z, ∀ p ∈ roughPrimes ⌈z⌉₊, t%p ∉ A p := by
  apply exists_survivor_top hz A hc hcard
  have hcoeff : 0 < sieveV z*(999921/1000000) :=
    mul_pos (sieveV_pos z) (by norm_num)
  have hfloor : lengthBudget z < (explicitLength z:ℝ) := by
    simpa only [explicitLength,Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (lengthBudget z)
  have hn := (remainder_normalized_le_budget hz).trans_lt hfloor
  have hprod := (div_lt_iff₀ hcoeff).mp hn
  have hr := top_remainder_bound hz
  change _ ≤ remainderEnvelope z at hr
  have hfinal := hr.trans_lt hprod
  simpa only [mul_assoc] using hfinal

end
end TwinJacobsthal.Pass111

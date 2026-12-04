import TwinJacobsthal.Pass114Remainder
import TwinJacobsthal.Pass113Count

set_option maxHeartbeats 2000000
namespace TwinJacobsthal.Pass114
open Goldbach.ArithmeticSupports Pass110 Pass112 Pass113
noncomputable section

/-- The general lower sieve count allows coincident or absent residues. -/
theorem survivor_lower_family {z k : ℝ} (hz : 19 ≤ z)
    (hk : 3 ≤ k) (hd : 8 < cubicDenominator k) (B : ℕ → Finset ℕ)
    (hc : ∀ p ∈ roughPrimes ⌈z⌉₊, ∀ a ∈ B p, a < p)
    (hcard : ∀ p ∈ roughPrimes ⌈z⌉₊, (B p).card ≤ 2) (L : ℕ) :
    (L:ℝ)*sieveV z*mainCoefficient k-remainderEnvelope z k ≤
      (survivorCount z B L:ℝ) := by
  obtain ⟨A,hA⟩ := extend_residues B hc hcard
  have hlo := survivor_lower hz hk hd A
    (fun p hp a ha => Finset.mem_range.mp ((hA p hp).2.1 ha))
    (fun p hp => (hA p hp).2.2) L
  change _ ≤ (survivorCount z A L:ℝ) at hlo
  have hm : (survivorCount z A L:ℝ) ≤ (survivorCount z B L:ℝ) := by
    exact_mod_cast survivorCount_antitone L (fun p hp => (hA p hp).1)
  exact hlo.trans hm

/-- A fully explicit count for every cutoff z >= 19. -/
theorem survivor_lower_power {z k : ℝ} (hz : 19 ≤ z)
    (hk : 3 ≤ k) (hd : 8 < cubicDenominator k) (B : ℕ → Finset ℕ)
    (hc : ∀ p ∈ roughPrimes ⌈z⌉₊, ∀ a ∈ B p, a < p)
    (hcard : ∀ p ∈ roughPrimes ⌈z⌉₊, (B p).card ≤ 2) (L : ℕ) :
    (L:ℝ)*sieveV z*mainCoefficient k-2*z^(2*k+1)*(Real.log z)^2 ≤
      (survivorCount z B L:ℝ) := by
  linarith only [survivor_lower_family hz hk hd B hc hcard L,
    envelope_power hz (show 0 ≤ k by linarith)]

/-- The finite remainder has been discharged at all admissible lower levels. -/
theorem survivor_lower_large {z k s : ℝ} (hz : Real.exp 6000 ≤ z)
    (hk : 3 ≤ k) (hd : 8 < cubicDenominator k) (hs : 2*k+101/100 ≤ s)
    (B : ℕ → Finset ℕ)
    (hc : ∀ p ∈ roughPrimes ⌈z⌉₊, ∀ a ∈ B p, a < p)
    (hcard : ∀ p ∈ roughPrimes ⌈z⌉₊, (B p).card ≤ 2)
    (L : ℕ) (hL : z^s ≤ (L:ℝ)) :
    (L:ℝ)*sieveV z*(mainCoefficient k-1/1000000) ≤
      (survivorCount z B L:ℝ) := by
  have hz19 : 19 ≤ z := by linarith [Real.add_one_le_exp (6000:ℝ)]
  linarith only [survivor_lower_family hz19 hk hd B hc hcard L,
    envelope_relative hz (show 0 ≤ k by linarith) hs L hL]

theorem survivor_lower_certified {z k s c : ℝ} (hz : Real.exp 6000 ≤ z)
    (hk : 3 ≤ k) (hd : 8 < cubicDenominator k) (hs : 2*k+101/100 ≤ s)
    (hcoef : c ≤ mainCoefficient k-1/1000000) (B : ℕ → Finset ℕ)
    (hc : ∀ p ∈ roughPrimes ⌈z⌉₊, ∀ a ∈ B p, a < p)
    (hcard : ∀ p ∈ roughPrimes ⌈z⌉₊, (B p).card ≤ 2)
    (L : ℕ) (hL : z^s ≤ (L:ℝ)) :
    (L:ℝ)*sieveV z*c ≤ (survivorCount z B L:ℝ) := by
  exact (mul_le_mul_of_nonneg_left hcoef
    (mul_nonneg (Nat.cast_nonneg L) (sieveV_pos z).le)).trans
      (survivor_lower_large hz hk hd hs B hc hcard L hL)

/-- Preserve the sharper upper-level main coefficient while improving its scale. -/
theorem survivor_lower_top {z s : ℝ} (hz : Real.exp 6000 ≤ z)
    (hs : 2301/100 ≤ s) (B : ℕ → Finset ℕ)
    (hc : ∀ p ∈ roughPrimes ⌈z⌉₊, ∀ a ∈ B p, a < p)
    (hcard : ∀ p ∈ roughPrimes ⌈z⌉₊, (B p).card ≤ 2)
    (L : ℕ) (hL : z^s ≤ (L:ℝ)) :
    (L:ℝ)*sieveV z*(12499/12500) ≤ (survivorCount z B L:ℝ) := by
  have hz19 : 19 ≤ z := by linarith [Real.add_one_le_exp (6000:ℝ)]
  obtain ⟨A,hA⟩ := extend_residues B hc hcard
  have hlo := Pass110.survivor_lower_top hz19 A
    (fun p hp a ha => Finset.mem_range.mp ((hA p hp).2.1 ha))
    (fun p hp => (hA p hp).2.2) L
  change _ ≤ (survivorCount z A L:ℝ) at hlo
  have hm : (survivorCount z A L:ℝ) ≤ (survivorCount z B L:ℝ) := by
    exact_mod_cast survivorCount_antitone L (fun p hp => (hA p hp).1)
  have hr := remainder_relative (k:=11) hz (by norm_num) (by linarith) L hL
  have he := Real.rpow_natCast z 11
  norm_num only [Nat.cast_ofNat] at he
  rw [he] at hr
  linarith only [hlo,hm,hr]

end
end TwinJacobsthal.Pass114

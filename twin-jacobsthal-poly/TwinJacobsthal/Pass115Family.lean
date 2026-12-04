import TwinJacobsthal.Pass115Loss
import TwinJacobsthal.Pass114Finite

set_option maxHeartbeats 2000000
namespace TwinJacobsthal.Pass115
open Goldbach.ArithmeticSupports Pass110 Pass112 Pass113
noncomputable section

def seededCoefficient (k : ℝ) : ℝ :=
  1-(153/50)*((64/9)/(cubicDenominator k-64/9))

theorem seededCoefficient_pos {k : ℝ} (hd : 6496/225 < cubicDenominator k) :
    0 < seededCoefficient k := by
  have hp : 0 < cubicDenominator k-64/9 := by linarith
  unfold seededCoefficient
  rw [show (153/50:ℝ)*((64/9)/(cubicDenominator k-64/9)) =
    (544/25)/(cubicDenominator k-64/9) by ring]
  exact sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith))

/-- Retaining the positive seed improves the old main coefficient. -/
theorem oldCoefficient_le_seeded {k : ℝ} (hd : 8 < cubicDenominator k) :
    mainCoefficient k ≤ seededCoefficient k := by
  have hr : (64/9:ℝ)/(cubicDenominator k-64/9) ≤ 8/(cubicDenominator k-8) := by
    apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
    nlinarith only [hd]
  unfold mainCoefficient seededCoefficient
  linarith only [hr]

theorem survivor_lower_seeded {z k : ℝ} (hz : 19 ≤ z)
    (hk : 4 ≤ k) (hd : 8 < cubicDenominator k) (B : ℕ → Finset ℕ)
    (hc : ∀ p ∈ roughPrimes ⌈z⌉₊, ∀ a ∈ B p, a < p)
    (hcard : ∀ p ∈ roughPrimes ⌈z⌉₊, (B p).card ≤ 2) (L : ℕ) :
    (L:ℝ)*sieveV z*seededCoefficient k-remainderEnvelope z k ≤
      (survivorCount z B L:ℝ) := by
  obtain ⟨A,hA⟩ := extend_residues B hc hcard
  have h := Pass111.survivor_lower_at (z:=z) (W:=z^k)
    (Real.rpow_pos_of_pos (by linarith) k)
    (fun p hp => normalizedJ_at_pos hz (by linarith) hd hp)
    (seeded_loss hz hk hd) A
    (fun p hp a ha => Finset.mem_range.mp ((hA p hp).2.1 ha))
    (fun p hp => (hA p hp).2.2) L
  change (L:ℝ)*sieveV z*seededCoefficient k-_ ≤ (survivorCount z A L:ℝ) at h
  have hr := remainder_bound (k:=k) hz
  have hm : (survivorCount z A L:ℝ) ≤ (survivorCount z B L:ℝ) := by
    exact_mod_cast survivorCount_antitone L (fun p hp => (hA p hp).1)
  linarith only [h,hr,hm]

theorem survivor_lower_large {z k s : ℝ} (hz : Real.exp 6000 ≤ z)
    (hk : 4 ≤ k) (hd : 8 < cubicDenominator k) (hs : 2*k+101/100 ≤ s)
    (B : ℕ → Finset ℕ)
    (hc : ∀ p ∈ roughPrimes ⌈z⌉₊, ∀ a ∈ B p, a < p)
    (hcard : ∀ p ∈ roughPrimes ⌈z⌉₊, (B p).card ≤ 2)
    (L : ℕ) (hL : z^s ≤ (L:ℝ)) :
    (L:ℝ)*sieveV z*(seededCoefficient k-1/1000000) ≤
      (survivorCount z B L:ℝ) := by
  have hz19 : 19 ≤ z := by linarith [Real.add_one_le_exp (6000:ℝ)]
  linarith only [survivor_lower_seeded hz19 hk hd B hc hcard L,
    Pass114.envelope_relative hz (show 0 ≤ k by linarith) hs L hL]

def seededLengthBudget (z k : ℝ) : ℝ :=
  (1/(4*seededCoefficient k))*(z-2)*(z^k+1)^2*(Real.log z)^4

def seededLength (z k : ℝ) : ℕ := ⌊seededLengthBudget z k⌋₊+1

theorem normalized_remainder_seeded {z k : ℝ} (hz : 19 ≤ z)
    (hd : 6496/225 < cubicDenominator k) :
    remainderEnvelope z k/(sieveV z*seededCoefficient k) ≤ seededLengthBudget z k := by
  have h := Pass111.normalized_density_budget (K:=(z-2)*(z^k+1)^2) hz
    (mul_nonneg (by linarith) (sq_nonneg _)) (seededCoefficient_pos hd)
  have he : (z-2)*(z^k+1)^2*(Real.log z)^4/(4*seededCoefficient k) =
      seededLengthBudget z k := by unfold seededLengthBudget; ring
  rw [he] at h
  exact h

theorem exists_survivor_seeded {z k : ℝ} (hz : 19 ≤ z)
    (hk : 4 ≤ k) (hd : 6496/225 < cubicDenominator k) (B : ℕ → Finset ℕ)
    (hc : ∀ p ∈ roughPrimes ⌈z⌉₊, ∀ a ∈ B p, a < p)
    (hcard : ∀ p ∈ roughPrimes ⌈z⌉₊, (B p).card ≤ 2) :
    ∃ t < seededLength z k, ∀ p ∈ roughPrimes ⌈z⌉₊, t%p ∉ B p := by
  have hcoeff := mul_pos (sieveV_pos z) (seededCoefficient_pos hd)
  have hfloor : seededLengthBudget z k < (seededLength z k:ℝ) := by
    simpa only [seededLength,Nat.cast_add,Nat.cast_one] using
      Nat.lt_floor_add_one (seededLengthBudget z k)
  have hr := (div_lt_iff₀ hcoeff).mp ((normalized_remainder_seeded hz hd).trans_lt hfloor)
  have hs := survivor_lower_seeded hz hk (by linarith) B hc hcard (seededLength z k)
  have hN : 0 < survivorCount z B (seededLength z k) := by
    have hR : (0:ℝ) < (survivorCount z B (seededLength z k):ℝ) := by
      linarith only [hr,hs]
    exact_mod_cast hR
  obtain ⟨t,ht⟩ := Finset.card_pos.mp hN
  have h := Finset.mem_filter.mp ht
  exact ⟨t,Finset.mem_range.mp h.1,h.2⟩

theorem seededLength_le_old {z k : ℝ} (hz : 19 ≤ z)
    (hd : 812/25 < cubicDenominator k) : seededLength z k ≤ explicitLength z k := by
  have hc := mainCoefficient_pos hd
  have hm := oldCoefficient_le_seeded (show 8 < cubicDenominator k by linarith)
  have hi := one_div_le_one_div_of_le (mul_pos (by norm_num : (0:ℝ) < 4) hc)
    (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 4))
  have hbudget : seededLengthBudget z k ≤ lengthBudget z k := by
    unfold seededLengthBudget lengthBudget
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hi (by linarith : 0 ≤ z-2)) (sq_nonneg _))
      (by positivity)
  exact Nat.add_le_add_right (Nat.floor_le_floor hbudget) 1

end
end TwinJacobsthal.Pass115

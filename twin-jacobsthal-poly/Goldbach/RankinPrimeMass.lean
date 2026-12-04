import Goldbach.RankinCorrection

/-! A kernel-checked finite mass certificate for 5<=p<2000.
Bounding all odd integers avoids trusting an external prime table. -/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace RankinSeries

/-- Units at scale 2000, rounded upwards. -/
def oddMassUnit (p : ℕ) : ℤ :=
  if 5 ≤ p ∧ p % 2 = 1 then FixedPoint.ceilDiv 4000 p else 0

def massBlocks : List ℤ := [6441,1412,835,603,472,386,333,300,250,250,
  200,200,200,167,150,150,150,150,150,150]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem mass_block_certificate (b : ℕ) (hb : b < 20) :
    (∑ j ∈ Finset.range 100, oddMassUnit (100*b+j)) = massBlocks[b]! := by
  interval_cases b <;> decide

theorem sum_range_blocks (f : ℕ → ℤ) (n m : ℕ) :
    (∑ i ∈ Finset.range (n*m), f i) =
      ∑ b ∈ Finset.range n, ∑ j ∈ Finset.range m, f (m*b+j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    simp only [Nat.mul_comm]

theorem odd_mass_certificate : (∑ p ∈ Finset.range 2000, oddMassUnit p) = 12949 := by
  change (∑ p ∈ Finset.range (20*100), oddMassUnit p) = 12949
  rw [sum_range_blocks]
  calc
    (∑ b ∈ Finset.range 20, ∑ j ∈ Finset.range 100, oddMassUnit (100*b+j)) =
        ∑ b ∈ Finset.range 20, massBlocks[b]! :=
      Finset.sum_congr rfl (fun b hb => mass_block_certificate b (Finset.mem_range.mp hb))
    _ = 12949 := by decide

theorem oddMassUnit_nonneg (p : ℕ) : 0 ≤ oddMassUnit p := by
  unfold oddMassUnit
  split_ifs with hp
  · have hpZ : (0 : ℤ) < p := by exact_mod_cast (show 0 < p by omega)
    have he := FixedPoint.le_ceilDiv 4000 hpZ
    have hn : (0 : ℝ) ≤ (FixedPoint.ceilDiv 4000 p : ℝ) :=
      (div_nonneg (by norm_num) (by positivity)).trans he
    exact_mod_cast hn
  · rfl

theorem prime_weight_le_units {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    2/(p : ℝ) ≤ (oddMassUnit p : ℝ)/2000 := by
  have hodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  rw [oddMassUnit, if_pos ⟨hp5,hodd⟩]
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hc := FixedPoint.le_ceilDiv 4000 hpZ
  push_cast at hc
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2000)).mpr
  convert hc using 1
  ring

/-- Strictly stronger than the mass<=12 premise of correction_tail24. -/
theorem small_prime_mass :
    (∑ p ∈ ArithmeticSupports.roughPrimes 2000, 2/(p : ℝ)) ≤ 12 := by
  have hsub : ArithmeticSupports.roughPrimes 2000 ⊆ Finset.range 2000 := by
    intro p hp
    exact Finset.mem_range.mpr (ArithmeticSupports.mem_roughPrimes.mp hp).1
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => oddMassUnit_nonneg p)
  rw [odd_mass_certificate] at hsum
  have hsumR : (∑ p ∈ ArithmeticSupports.roughPrimes 2000, (oddMassUnit p : ℝ)) ≤ 12949 :=
    by exact_mod_cast hsum
  calc
    (∑ p ∈ ArithmeticSupports.roughPrimes 2000, 2/(p : ℝ)) ≤
        ∑ p ∈ ArithmeticSupports.roughPrimes 2000, (oddMassUnit p : ℝ)/2000 := by
      apply Finset.sum_le_sum
      intro p hp
      have hm := ArithmeticSupports.mem_roughPrimes.mp hp
      exact prime_weight_le_units hm.2.2 hm.2.1
    _ = (∑ p ∈ ArithmeticSupports.roughPrimes 2000, (oddMassUnit p : ℝ))/2000 :=
      by simp only [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ 12949/2000 := div_le_div_of_nonneg_right hsumR (by norm_num)
    _ ≤ 12 := by norm_num

end RankinSeries
end Goldbach

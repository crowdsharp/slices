import Goldbach.RankinPrimeMass

/-! Kernel-checked mass bound for revision 4's cutoff of 20,000.
The certificate bounds all odd integers, so no prime table is trusted. -/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace RankinSeries

def massBlock20k (b : ℕ) : ℤ :=
  if b < 20 then massBlocks[b]! else if b < 40 then 100 else 50

set_option maxRecDepth 4000 in
set_option maxHeartbeats 30000000 in
theorem mass_block_20k_certificate (b : ℕ) (hb : b < 200) :
    (∑ j ∈ Finset.range 100, oddMassUnit (100*b+j)) = massBlock20k b := by
  by_cases hsmall : b < 20
  · simpa [massBlock20k, hsmall] using mass_block_certificate b hsmall
  · have hlo : 20 ≤ b := by omega
    interval_cases b <;> decide

set_option maxRecDepth 4000 in
theorem odd_mass_20k_certificate :
    (∑ p ∈ Finset.range 20000, oddMassUnit p) = 22949 := by
  change (∑ p ∈ Finset.range (200*100), oddMassUnit p) = 22949
  rw [sum_range_blocks]
  calc
    (∑ b ∈ Finset.range 200, ∑ j ∈ Finset.range 100, oddMassUnit (100*b+j)) =
        ∑ b ∈ Finset.range 200, massBlock20k b :=
      Finset.sum_congr rfl (fun b hb => mass_block_20k_certificate b (Finset.mem_range.mp hb))
    _ = 22949 := by decide

/-- Transfer a rounded odd-integer mass certificate to the actual prime set. -/
theorem prime_mass_le_of_odd_mass {cutoff : ℕ} {N : ℤ}
    (hcert : (∑ p ∈ Finset.range cutoff, oddMassUnit p) ≤ N) :
    (∑ p ∈ ArithmeticSupports.roughPrimes cutoff, 2/(p : ℝ)) ≤ (N : ℝ)/2000 := by
  have hsub : ArithmeticSupports.roughPrimes cutoff ⊆ Finset.range cutoff := by
    intro p hp
    exact Finset.mem_range.mpr (ArithmeticSupports.mem_roughPrimes.mp hp).1
  have hsum := (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun p _ _ => oddMassUnit_nonneg p)).trans hcert
  have hsumR : (∑ p ∈ ArithmeticSupports.roughPrimes cutoff, (oddMassUnit p : ℝ)) ≤ N :=
    by exact_mod_cast hsum
  calc
    (∑ p ∈ ArithmeticSupports.roughPrimes cutoff, 2/(p : ℝ)) ≤
        ∑ p ∈ ArithmeticSupports.roughPrimes cutoff, (oddMassUnit p : ℝ)/2000 := by
      apply Finset.sum_le_sum
      intro p hp
      have hm := ArithmeticSupports.mem_roughPrimes.mp hp
      exact prime_weight_le_units hm.2.2 hm.2.1
    _ = (∑ p ∈ ArithmeticSupports.roughPrimes cutoff, (oddMassUnit p : ℝ))/2000 :=
      by simp only [div_eq_mul_inv, Finset.sum_mul]
    _ ≤ (N : ℝ)/2000 := div_le_div_of_nonneg_right hsumR (by norm_num)

theorem prime_mass_20k_sharp :
    (∑ p ∈ ArithmeticSupports.roughPrimes 20000, 2/(p : ℝ)) ≤ 22949/2000 :=
  prime_mass_le_of_odd_mass odd_mass_20k_certificate.le

/-- The enlarged cutoff still meets the exact mass hypothesis of correction_tail24. -/
theorem prime_mass_20k :
    (∑ p ∈ ArithmeticSupports.roughPrimes 20000, 2/(p : ℝ)) ≤ 12 :=
  prime_mass_20k_sharp.trans (by norm_num)

end RankinSeries
end Goldbach

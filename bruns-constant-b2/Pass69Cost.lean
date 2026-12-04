import Pass69Arithmetic
import Pass68Global

namespace TwinBrunSieve.Certificate69
open scoped BigOperators
open Certificate52 Certificate53 Certificate56 Certificate68

theorem normalizedCost_identity {q : ℕ} :
    (normalizedCost q : ℝ) = 1021813/15000000 +
      (8988/10000) * (fareyRadiusStar 2000 q)⁻¹ / 2000000000 := by
  rw [fareyRadiusStar_inv]
  push_cast [normalizedCost]
  ring

theorem credit_le_cost {q : ℕ} (hq : q ∈ Finset.Icc 1 2000)
    {t L : ℝ} (ht : 2000000000 ≤ t) (hL : 0 ≤ L) (hLt : L ≤ 1021813/15000000*t) :
    (credit q : ℝ)/10000000 ≤
      t*((fiveRoughSieve q : ℝ)/(L+(8988/10000)*(fareyRadiusStar 2000 q)⁻¹)) := by
  obtain ⟨hq1,hq2⟩ := Finset.mem_Icc.mp hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hi := inv_pos.mpr (fareyRadiusStar_pos hq0 (by exact_mod_cast hq2 : (q:ℝ) ≤ 2000))
  have hd : (0:ℝ) < (normalizedCost q : ℝ) := by rw [normalizedCost_identity]; positivity
  have hdQ : 0 < normalizedCost q := by exact_mod_cast hd
  have hw := fiveRoughSieve_nonneg_real q
  have hwQ : 0 ≤ weight q := by rw [weight_eq (by omega : q ≠ 0)]; exact_mod_cast hw
  have hcQ : (credit q : ℚ) ≤ 10000000 * weight q / normalizedCost q :=
    Nat.floor_le (by positivity)
  rw [weight_eq (by omega : q ≠ 0)] at hcQ
  have hc : (credit q : ℝ) ≤ 10000000 * (fiveRoughSieve q : ℝ) / (normalizedCost q : ℝ) := by
    exact_mod_cast hcQ
  have hpos : 0 < L+(8988/10000)*(fareyRadiusStar 2000 q)⁻¹ := by positivity
  have hden : L+(8988/10000)*(fareyRadiusStar 2000 q)⁻¹ ≤ (normalizedCost q : ℝ)*t := by
    rw [normalizedCost_identity]
    nlinarith only [hLt, mul_nonneg (sub_nonneg.mpr ht) hi.le]
  calc
    (credit q : ℝ)/10000000 ≤ (fiveRoughSieve q : ℝ)/(normalizedCost q : ℝ) := by rw [mul_div_assoc] at hc; linarith only [hc]
    _ ≤ _ := by
      rw [← mul_div_assoc, div_le_div_iff₀ hd hpos]
      nlinarith only [mul_le_mul_of_nonneg_left hden hw]

theorem reciprocal_sum_bound {t L : ℝ} (ht : 2000000000 ≤ t) (hL : 0 ≤ L)
    (hLt : L ≤ 1021813/15000000*t) :
    (blockSum credit 1 2000 : ℝ)/10000000 ≤
      t*(∑ q ∈ Finset.Icc (1 : ℕ) 2000,
        (fiveRoughSieve q : ℝ)/(L+(8988/10000)*(fareyRadiusStar 2000 q)⁻¹)) := by
  rw [blockSum_eq, show 1+2000 = 2000+1 by rfl, Nat.Ico_succ_right, Nat.cast_sum,
    Finset.sum_div, Finset.mul_sum]
  exact Finset.sum_le_sum fun q hq => credit_le_cost hq ht hL hLt

end TwinBrunSieve.Certificate69

import Goldbach.V61MidpointRung10Richert
import Goldbach.V61MidpointRung10ExactCore

/-! Use the exact linear CRT bound on the near-prime part of the Richert penalty. -/
set_option maxRecDepth 4000
open scoped BigOperators
namespace Goldbach.MidpointSift.Rung10Extended

open ArithmeticSupports SelbergCounting LogGridDP
open SourcePower.Rung10 SourcePower.Rung10.Budget

noncomputable section

def nearLinearRate (m : ℕ) : ℝ :=
  402128/1000000+(1594323/((m : ℝ)*(155003625/1013004019)))*279

theorem normalized_near_richert_budget_linear (N L m : ℕ) (W : ℕ → ℝ)
    (hm : 50000000000 ≤ m) (hL : m ≤ L) :
    cappedRichertBudget N primes.toFinset (deletionSet.filter (fun q => q<5000)) L sourceA W /
      ((L : ℝ)*goldbachDensity N primes.toFinset) ≤ nearLinearRate m := by
  let Q := deletionSet.filter (fun q => q<5000)
  let E := 1594323/((m : ℝ)*(155003625/1013004019))
  let X := (L : ℝ)*goldbachDensity N primes.toFinset
  have hX : 0 < X := core_denominator_pos N L (by omega)
  have hmR : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hD : (m : ℝ)*(155003625/1013004019) ≤ X :=
    mul_le_mul (by exact_mod_cast hL) (density_lower N) (by norm_num) (Nat.cast_nonneg L)
  have hE : 0 ≤ E := by unfold E; positivity
  have hroot : (∏ p ∈ primes.toFinset, (1+(nu N p : ℝ)))/X ≤ E :=
    (div_le_div_of_nonneg_right (root_mass_upper N) hX.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) hD)
  unfold cappedRichertBudget
  rw [Finset.sum_div]
  calc
    _ ≤ ∑ p ∈ Q, richertWeight sourceA p*(1/(p : ℝ)+E) := by
      apply Finset.sum_le_sum
      intro p hp
      rw [mul_div_assoc]
      have h := capped_linear_normalized N L p 1 (fun q hq => (primes_valid q hq).2)
        (by omega) (deletionSet_valid p (Finset.mem_filter.mp hp).1).1.pos (W p)
      push_cast at h
      simp only [pow_one] at h
      exact mul_le_mul_of_nonneg_left (h.trans (add_le_add_left hroot _)) (richertWeight_nonneg _ _)
    _ = (∑ p ∈ Q, richertWeight sourceA p/(p : ℝ))+E*(∑ p ∈ Q, richertWeight sourceA p) := by
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib,Finset.mul_sum]
      exact congrArg₂ (·+·) (Finset.sum_congr rfl (fun p _ => by ring))
        (Finset.sum_congr rfl (fun p _ => by ring))
    _ ≤ nearLinearRate m :=
      add_le_add reciprocal_bounds.1 (mul_le_mul_of_nonneg_left weight_bounds.1 hE)

end
end Goldbach.MidpointSift.Rung10Extended
import Goldbach.V61MidpointRung10Deletion
import Goldbach.FullProductSieve

/-! The fixed thirteen-prime core admits the complete CRT inclusion-exclusion. -/
namespace Goldbach.MidpointSift.Rung10Extended

open ArithmeticSupports SelbergCounting
open SourcePower.Rung10 SourcePower.Rung10.Budget
open scoped BigOperators

noncomputable section

theorem exact_finite_core_lower (N r L : ℕ) (hL : 50000000000 ≤ L)
    (hw : ∀ t<L, 1*(6*t+r)≤N) :
    (99975/100000 : ℝ)*((L : ℝ)*goldbachDensity N primes.toFinset) ≤
      (survivorCount (Finset.range L) primes.toFinset (fun _ => True) (productBad N 1 6 r) : ℝ) := by
  let X := (L : ℝ)*goldbachDensity N primes.toFinset
  have hD : (50000000000 * (155003625/1013004019) : ℝ) ≤ X :=
    mul_le_mul (by exact_mod_cast hL) (density_lower N) (by norm_num) (Nat.cast_nonneg L)
  have hrem : (1594323 : ℝ) ≤ (1-99975/100000)*X := by
    exact (by norm_num : (1594323 : ℝ) ≤ (1-99975/100000)*(50000000000*(155003625/1013004019))).trans
      (mul_le_mul_of_nonneg_left hD (by norm_num))
  have hcore := (scaled_product_linear_discrepancy N 1 6 r L
    (fun p hp => (primes_valid p hp).1) (fun p _ => Nat.coprime_one_left p)
      wheel_coprime_six hw).trans (root_mass_upper N)
  have h := (abs_le.mp hcore).1
  change -(1594323 : ℝ) ≤ _ - X at h
  change (99975/100000 : ℝ)*X ≤ _
  linarith only [h,hrem]

end
end Goldbach.MidpointSift.Rung10Extended
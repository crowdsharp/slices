import TwinJacobsthal.SieveProductFactorization
import TwinJacobsthal.FirstMomentSieve

open scoped BigOperators
namespace TwinJacobsthal
noncomputable section

/-- Inclusive cutoff used by the actual rough-pair family. -/
def sieveVInclusive (z : ℝ) : ℝ := sieveVPartialProduct (⌊z⌋₊ + 1)

theorem sieveV_eq_twoResidueDensity (z : ℝ) :
    sieveV z = (twoResidueDensity (strictSievePrimes z) : ℝ) := by
  rw [sieveV_eq_prime_product, twoResidueDensity]
  push_cast
  rfl

theorem sieveVInclusive_eq_twoResidueDensity (z : ℝ) :
    sieveVInclusive z = (twoResidueDensity (millsSixPrimes z) : ℝ) := by
  unfold sieveVInclusive sieveVPartialProduct twoResidueDensity
  push_cast
  simp only [millsSixPrimes, roughSievePrimes, Finset.prod_filter, sieveVFactorNat]
  apply Finset.prod_congr rfl
  intro n hn
  by_cases hp : n.Prime <;> by_cases h5 : 5 ≤ n <;> simp [hp, h5]

theorem sieveVFactorNat_ge_three_fifths (n : ℕ) : (3 / 5 : ℝ) ≤ sieveVFactorNat n := by
  unfold sieveVFactorNat
  split_ifs with hp
  · have hn : (5 : ℝ) ≤ n := by exact_mod_cast hp.2
    have hh : 2 / (n : ℝ) ≤ 2 / 5 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn
    linarith
  · norm_num

/-- Passing from p<z to p<=z costs at most a single factor, uniformly at least 3/5. -/
theorem sieveVInclusive_bounds (z : ℝ) :
    (3 / 5 : ℝ) * sieveV z ≤ sieveVInclusive z ∧ sieveVInclusive z ≤ sieveV z := by
  have h1 := Nat.ceil_le_floor_add_one z
  have h2 : ⌊z⌋₊ + 1 ≤ ⌈z⌉₊ + 1 := Nat.add_le_add_right (Nat.floor_le_ceil z) 1
  constructor
  · calc
      (3 / 5 : ℝ) * sieveV z ≤ sieveV z * sieveVFactorNat ⌈z⌉₊ := by
        nlinarith [mul_le_mul_of_nonneg_left (sieveVFactorNat_ge_three_fifths ⌈z⌉₊)
          (sieveV_pos z).le]
      _ = sieveVPartialProduct (⌈z⌉₊ + 1) := by
        rw [sieveVPartialProduct, Finset.prod_range_succ]
        rfl
      _ ≤ sieveVInclusive z := sieveVPartialProduct_antitone h2
  · exact sieveVPartialProduct_antitone h1

/-- Exact jump at an integer cutoff; composite and small-prime cutoffs have factor one. -/
theorem sieveVInclusive_nat (n : ℕ) :
    sieveVInclusive (n : ℝ) = sieveV (n : ℝ) * sieveVFactorNat n := by
  simp only [sieveVInclusive, sieveV, Nat.floor_natCast, Nat.ceil_natCast,
    sieveVPartialProduct, Finset.prod_range_succ]

theorem sieveVInclusive_nat_prime {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    sieveVInclusive (p : ℝ) = sieveV (p : ℝ) * (1 - 2 / (p : ℝ)) := by
  rw [sieveVInclusive_nat]
  simp only [sieveVFactorNat, if_pos (show p.Prime ∧ 5 ≤ p from ⟨hp, h5⟩)]

/-- A lower envelope for the strict product transfers to the actual support. -/
theorem sieveVInclusive_log_lower {z B : ℝ}
    (hB : B ≤ sieveV z * (Real.log z)^2) :
    (3 / 5 : ℝ) * B ≤ sieveVInclusive z * (Real.log z)^2 := by
  have h := mul_le_mul_of_nonneg_right (sieveVInclusive_bounds z).1 (sq_nonneg (Real.log z))
  linarith

end
end TwinJacobsthal

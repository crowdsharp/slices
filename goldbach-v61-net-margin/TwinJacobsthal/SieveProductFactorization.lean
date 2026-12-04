import TwinJacobsthal.MillsSixExamples
import TwinJacobsthal.TwinConstantTailBounds
import Mathlib.Tactic.NormNum.Prime

open scoped BigOperators
open Filter Topology
namespace TwinJacobsthal
noncomputable section

def mertensFactorNat (n : ℕ) : ℝ := if n.Prime then 1 - 1 / (n : ℝ) else 1
def sieveVFactorNat (n : ℕ) : ℝ := if n.Prime ∧ 5 ≤ n then 1 - 2 / (n : ℝ) else 1
def mertensPartialProduct (N : ℕ) : ℝ := ∏ n ∈ Finset.range N, mertensFactorNat n
def sieveVPartialProduct (N : ℕ) : ℝ := ∏ n ∈ Finset.range N, sieveVFactorNat n

/-- The natural ceiling implements the strict real cutoff p<z, including at primes. -/
def mertensProduct (z : ℝ) : ℝ := mertensPartialProduct ⌈z⌉₊
def sieveV (z : ℝ) : ℝ := sieveVPartialProduct ⌈z⌉₊
def strictSievePrimes (z : ℝ) : Finset ℕ :=
  (Finset.range ⌈z⌉₊).filter (fun p => p.Prime ∧ 5 ≤ p)

theorem mem_strictSievePrimes (z : ℝ) (p : ℕ) :
    p ∈ strictSievePrimes z ↔ p.Prime ∧ 5 ≤ p ∧ (p : ℝ) < z := by
  simp only [strictSievePrimes, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]
  tauto

theorem sieveV_eq_prime_product (z : ℝ) :
    sieveV z = ∏ p ∈ strictSievePrimes z, (1 - 2 / (p : ℝ)) := by
  simp only [sieveV, sieveVPartialProduct, sieveVFactorNat, strictSievePrimes,
    Finset.prod_filter]

theorem mertensFactorNat_pos (n : ℕ) : 0 < mertensFactorNat n := by
  unfold mertensFactorNat
  split_ifs with hp
  · have hn : (1 : ℝ) < n := by exact_mod_cast hp.one_lt
    exact sub_pos.mpr ((div_lt_one (by linarith : (0 : ℝ) < n)).mpr hn)
  · norm_num

theorem mertensFactorNat_le_one (n : ℕ) : mertensFactorNat n ≤ 1 := by
  unfold mertensFactorNat
  split_ifs <;> first | exact sub_le_self _ (by positivity) | rfl

theorem sieveVFactorNat_pos (n : ℕ) : 0 < sieveVFactorNat n := by
  unfold sieveVFactorNat
  split_ifs with hp
  · have hn : (5 : ℝ) ≤ n := by exact_mod_cast hp.2
    exact sub_pos.mpr ((div_lt_one (by linarith : (0 : ℝ) < n)).mpr (by linarith))
  · norm_num

theorem sieveVFactorNat_le_one (n : ℕ) : sieveVFactorNat n ≤ 1 := by
  unfold sieveVFactorNat
  split_ifs <;> first | exact sub_le_self _ (by positivity) | rfl

theorem mertensPartialProduct_pos (N : ℕ) : 0 < mertensPartialProduct N :=
  Finset.prod_pos (fun n _ => mertensFactorNat_pos n)

theorem sieveV_pos (z : ℝ) : 0 < sieveV z := by
  unfold sieveV sieveVPartialProduct
  exact Finset.prod_pos (fun n _ => sieveVFactorNat_pos n)

theorem sieveVPartialProduct_antitone : Antitone sieveVPartialProduct := by
  intro N M hNM
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hNM
  rw [sieveVPartialProduct, Finset.prod_range_add]
  apply mul_le_of_le_one_right (Finset.prod_nonneg (fun n _ => (sieveVFactorNat_pos n).le))
  exact Finset.prod_le_one (fun n _ => (sieveVFactorNat_pos _).le)
    (fun n _ => sieveVFactorNat_le_one _)

theorem sieveV_antitone : Antitone sieveV :=
  sieveVPartialProduct_antitone.comp_monotone Nat.ceil_mono

theorem sieveVFactorNat_twin_mertens {n : ℕ} (hn : 4 ≤ n) :
    sieveVFactorNat n = twinPrimeFactorNat n * (mertensFactorNat n)^2 := by
  by_cases hp : n.Prime
  · have h5 : 5 ≤ n := by
      have h4 : n ≠ 4 := by intro he; subst n; exact (by decide : ¬ Nat.Prime 4) hp
      omega
    have h : (5 : ℝ) ≤ n := by exact_mod_cast h5
    simp only [sieveVFactorNat, twinPrimeFactorNat, mertensFactorNat,
      if_pos hp, if_pos (show n.Prime ∧ 5 ≤ n from ⟨hp, h5⟩),
      if_pos (show n.Prime ∧ 3 ≤ n from ⟨hp, by omega⟩)]
    rw [twinLocalFactor_eq_ratio (by linarith)]
    have h0 : (n : ℝ) ≠ 0 := by linarith
    have h1 : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp [h0, h1]
    ring
  · simp [sieveVFactorNat, twinPrimeFactorNat, mertensFactorNat, hp]

/-- The factors removed at 2 and 3 give exactly 12. -/
theorem sieveVPartialProduct_factorization {N : ℕ} (hN : 4 ≤ N) :
    sieveVPartialProduct N = 12 * twinPrimePartialProduct N * (mertensPartialProduct N)^2 := by
  induction N, hN using Nat.le_induction with
  | base =>
    norm_num [sieveVPartialProduct, twinPrimePartialProduct, mertensPartialProduct,
      sieveVFactorNat, twinPrimeFactorNat, mertensFactorNat, twinLocalFactor,
      Finset.prod_range_succ]
  | succ N hN ih =>
    simp only [sieveVPartialProduct, twinPrimePartialProduct, mertensPartialProduct,
      Finset.prod_range_succ] at ih ⊢
    rw [ih, sieveVFactorNat_twin_mertens hN]
    ring

theorem sieveV_factorization {z : ℝ} (hz : 3 < z) :
    sieveV z = 12 * twinPrimePartialProduct ⌈z⌉₊ * (mertensProduct z)^2 := by
  exact sieveVPartialProduct_factorization (by have : (3 : ℕ) < ⌈z⌉₊ := Nat.lt_ceil.mpr hz; omega)

theorem sieveV_twin_constant_lower {z : ℝ} (hz : 3 < z) :
    12 * twinPrimeConstant * (mertensProduct z)^2 ≤ sieveV z := by
  have hN : 3 ≤ ⌈z⌉₊ := by have : (3 : ℕ) < ⌈z⌉₊ := Nat.lt_ceil.mpr hz; omega
  rw [sieveV_factorization hz]
  nlinarith [mul_le_mul_of_nonneg_right (twinPrimeConstant_partial_bounds hN).2
    (sq_nonneg (mertensProduct z))]

/-- Any checked finite twin product supplies a uniform later upper factor. -/
theorem sieveV_partial_upper {z : ℝ} (hz : 3 < z) (N : ℕ) (hN : N ≤ ⌈z⌉₊) :
    sieveV z ≤ 12 * twinPrimePartialProduct N * (mertensProduct z)^2 := by
  rw [sieveV_factorization hz]
  nlinarith [mul_le_mul_of_nonneg_right (twinPrimePartialProduct_antitone hN)
    (sq_nonneg (mertensProduct z))]

end
end TwinJacobsthal

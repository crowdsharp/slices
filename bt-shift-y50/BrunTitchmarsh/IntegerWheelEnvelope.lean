import BrunTitchmarsh.ExactWheelEnvelope
import Mathlib.Data.Int.GCD

/-! The manuscript's wheel counts for every integer starting shift. -/
namespace BrunTitchmarsh
open Finset

def intUnitIndicator (Q : ℕ) (z : ℤ) : ℤ := if Int.gcd z Q = 1 then 1 else 0

def intBlock (Q : ℕ) (a : ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ range n, intUnitIndicator Q (a + i + 1)

theorem int_gcd_emod (z : ℤ) (Q : ℕ) : Int.gcd (z % Q) Q = Int.gcd z Q := by
  apply Nat.dvd_antisymm
  · apply Int.natCast_dvd_natCast.mp
    apply Int.dvd_coe_gcd
    · have h : (Int.gcd (z % Q) Q : ℤ) ∣ z % Q + (Q : ℤ) * (z / Q) :=
        dvd_add Int.gcd_dvd_left (dvd_mul_of_dvd_left Int.gcd_dvd_right _)
      simpa only [Int.emod_add_ediv] using h
    · exact Int.gcd_dvd_right
  · apply Int.natCast_dvd_natCast.mp
    apply Int.dvd_coe_gcd
    · have he : z % Q = z - (Q : ℤ) * (z / Q) := by
        linarith [Int.emod_add_ediv z Q]
      rw [he]
      exact dvd_sub Int.gcd_dvd_left (dvd_mul_of_dvd_left Int.gcd_dvd_right _)
    · exact Int.gcd_dvd_right

theorem intUnitIndicator_nat (Q n : ℕ) : intUnitIndicator Q n = unitIndicator Q n := by
  rfl

theorem intUnitIndicator_congr_mod {Q : ℕ} {a b : ℤ} (h : a % Q = b % Q) :
    intUnitIndicator Q a = intUnitIndicator Q b := by
  unfold intUnitIndicator
  rw [← int_gcd_emod a Q, h, int_gcd_emod]

theorem intBlock_eq_nat_mod {Q : ℕ} (hQ : 0 < Q) (a : ℤ) (n : ℕ) :
    intBlock Q a n = block Q (a % Q).toNat n := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [← intUnitIndicator_nat]
  apply intUnitIndicator_congr_mod
  push_cast
  have hr : ((a % Q).toNat : ℤ) = a % Q :=
    Int.toNat_of_nonneg (Int.emod_nonneg a (by positivity))
  rw [hr]
  simp only [Int.add_emod, Int.emod_emod]

theorem intBlock_nat (Q a n : ℕ) : intBlock Q a n = block Q a n := by
  apply Finset.sum_congr rfl
  intro i hi
  have h := intUnitIndicator_nat Q (a+i+1)
  simpa only [Nat.cast_add, Nat.cast_one] using h

theorem intBlock_le_upperEnvelope {Q : ℕ} (hQ : 0 < Q) (a : ℤ) (n : ℕ) :
    intBlock Q a n ≤ (upperEnvelope Q n : ℤ) := by
  rw [intBlock_eq_nat_mod hQ]
  exact block_le_upperEnvelope hQ _ _

theorem intBlock_decompose {Q : ℕ} (hQ : 0 < Q) (a : ℤ) (q s : ℕ) :
    intBlock Q a (q * Q + s) = (q : ℤ) * Q.totient + block Q (a % Q).toNat s := by
  rw [intBlock_eq_nat_mod hQ, block_decompose, mass_eq_totient]

theorem intBlock_div_mod {Q : ℕ} (hQ : 0 < Q) (a : ℤ) (n : ℕ) :
    intBlock Q a n = (n / Q : ℕ) * (Q.totient : ℤ) + block Q (a % Q).toNat (n % Q) := by
  have he : n / Q * Q + n % Q = n := by simpa [Nat.mul_comm] using Nat.div_add_mod n Q
  simpa only [he] using intBlock_decompose hQ a (n / Q) (n % Q)

theorem intBlock_isGreatest {Q : ℕ} (hQ : 0 < Q) (n : ℕ) :
    IsGreatest {z : ℤ | ∃ a : ℤ, z = intBlock Q a n} (upperEnvelope Q n : ℤ) := by
  obtain ⟨a, _, ha⟩ := upperEnvelope_attained hQ n
  refine ⟨⟨a, ?_⟩, ?_⟩
  · rw [intBlock_nat, ha]
  · rintro z ⟨a, rfl⟩
    exact intBlock_le_upperEnvelope hQ a n

end BrunTitchmarsh

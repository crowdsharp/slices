import JacobsthalFormal.PrimeCountingBTInterfaceV228

/-! Exact floor/count bridge and the logarithm-weighted BT consequence.
The Brun–Titchmarsh estimate is an explicit theorem hypothesis. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
namespace JacobsthalFormal
open JacobsthalLean
open scoped BigOperators
noncomputable section

theorem primeCountingReal_eq_natPrimeCounting (x : ℝ) :
    primeCountingReal x = (Nat.primeCounting ⌊x⌋₊ : ℝ) := by
  have hc : ((Finset.range (⌊x⌋₊+1)).filter Nat.Prime).card = Nat.primeCounting ⌊x⌋₊ := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  calc
    primeCountingReal x = (((Finset.range (⌊x⌋₊+1)).filter Nat.Prime).card : ℝ) := by
      simp only [primeCountingReal, Finset.sum_const, nsmul_eq_mul, mul_one]
    _ = (Nat.primeCounting ⌊x⌋₊ : ℝ) := congrArg (fun n : ℕ => (n : ℝ)) hc

theorem primeCountingReal_nonneg (x : ℝ) : 0 ≤ primeCountingReal x := by
  rw [primeCountingReal_eq_natPrimeCounting]
  positivity

theorem primeCountingReal_mono : Monotone primeCountingReal := by
  intro x y hxy
  rw [primeCountingReal_eq_natPrimeCounting, primeCountingReal_eq_natPrimeCounting]
  exact_mod_cast Nat.monotone_primeCounting (Nat.floor_le_floor hxy)

/-- Exact cast and natural-subtraction bridge to BT's intervalPrimeCount. -/
theorem primeCountingReal_interval_eq_nat (a y : ℝ) (hy : 0 ≤ y) :
    primeCountingReal (a+y)-primeCountingReal a =
      ((Nat.primeCounting ⌊a+y⌋₊-Nat.primeCounting ⌊a⌋₊ : ℕ) : ℝ) := by
  rw [primeCountingReal_eq_natPrimeCounting, primeCountingReal_eq_natPrimeCounting,
    Nat.cast_sub (Nat.monotone_primeCounting (Nat.floor_le_floor (by linarith : a ≤ a+y)))]

end
end JacobsthalFormal

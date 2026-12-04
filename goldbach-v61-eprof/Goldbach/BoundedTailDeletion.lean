import Goldbach.BoundedSquareWindow

/-! Six-wheel improvements to the proved elementary product-square deletion tails. -/
open scoped BigOperators
open Classical
noncomputable section
namespace Goldbach
namespace SelbergCounting

def boundedTailProductBudget (N : ℕ) (P : Finset ℕ) (L z : ℕ) : ℝ :=
  2*(L : ℝ)*boundedWheelSquareTail z (Nat.sqrt N)+
    2*((squarePrimeWindow N P).filter (fun q => ¬q ∣ N)).card+
    ((L : ℝ)/z+1)*(Real.log (∏ q ∈ (deletionPrimeWindow N P).filter (fun q => q ∣ N), q : ℕ)/Real.log z)

def boundedElementaryProductBudget (N L z : ℕ) : ℝ :=
  2*(L : ℝ)*boundedWheelSquareTail z (Nat.sqrt N)+2*boundedWheelPrimeCount z (Nat.sqrt N)+
    ((L : ℝ)/z+1)*(Real.log N/Real.log z)

theorem orderedProductBudget_le_bounded_tail {N z : ℕ} (hz : 5 ≤ z)
    (P : Finset ℕ) (L : ℕ) (hcover : PrimeCutoffCovered P z) (Ws Wc : ℕ → ℝ) :
    orderedProductBudget N P L Ws Wc ≤ boundedTailProductBudget N P L z := by
  have hs := finite_prime_square_bounded_cost
    ((squarePrimeWindow N P).filter (fun q => ¬q ∣ N)) z (Nat.sqrt N) L hz
    (fun q hq => (mem_deletionPrimeWindow.mp
      (squarePrimeWindow_subset N P (Finset.mem_filter.mp hq).1)).2.1)
    (fun q hq => deletionPrimeWindow_ge_cutoff hcover
      (squarePrimeWindow_subset N P (Finset.mem_filter.mp hq).1))
    (fun _ hq => Nat.le_sqrt'.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2)
  have hc := prime_set_linear_cost_bound
    ((deletionPrimeWindow N P).filter (fun q => q ∣ N)) L (show 1 < z by omega)
    (fun q hq => (mem_deletionPrimeWindow.mp (Finset.mem_filter.mp hq).1).2.1)
    (fun _ hq => deletionPrimeWindow_ge_cutoff hcover (Finset.mem_filter.mp hq).1)
  exact (orderedProductBudget_le_bare_sums N L P Ws Wc).trans (add_le_add hs hc)

theorem boundedTailProductBudget_le_bounded_elementary {N z : ℕ} (hN : 0 < N) (hz : 5 ≤ z)
    (L : ℕ) (P : Finset ℕ) (hcover : PrimeCutoffCovered P z) :
    boundedTailProductBudget N P L z ≤ boundedElementaryProductBudget N L z := by
  have hc := (Finset.card_filter_le (squarePrimeWindow N P) (fun q => ¬q ∣ N)).trans
    (squarePrimeWindow_card_le_bounded hz P hcover)
  have hcr : (((squarePrimeWindow N P).filter (fun q => ¬q ∣ N)).card : ℝ) ≤
      boundedWheelPrimeCount z (Nat.sqrt N) := by exact_mod_cast hc
  have hp := prime_divisor_product_log_le
    ((deletionPrimeWindow N P).filter (fun q => q ∣ N)) hN
    (fun q hq => (mem_deletionPrimeWindow.mp (Finset.mem_filter.mp hq).1).2.1)
    (fun _ hq => (Finset.mem_filter.mp hq).2)
  have hzlog : 0 ≤ Real.log (z : ℝ) := (Real.log_pos (by exact_mod_cast (show 1 < z by omega))).le
  have hc := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp hzlog)
    (show 0 ≤ (L : ℝ)/z+1 by positivity)
  unfold boundedTailProductBudget boundedElementaryProductBudget
  linarith

theorem orderedProductBudget_le_bounded_elementary {N z : ℕ} (hN : 0 < N) (hz : 5 ≤ z)
    (P : Finset ℕ) (L : ℕ) (hcover : PrimeCutoffCovered P z) (Ws Wc : ℕ → ℝ) :
    orderedProductBudget N P L Ws Wc ≤ boundedElementaryProductBudget N L z :=
  (orderedProductBudget_le_bounded_tail hz P L hcover Ws Wc).trans
    (boundedTailProductBudget_le_bounded_elementary hN hz L P hcover)

/-- A universal cutoff-five form, even when no primes were pre-sieved. -/
theorem orderedProductBudget_le_bounded_elementary_five {N : ℕ} (hN : 0 < N)
    (P : Finset ℕ) (L : ℕ) (Ws Wc : ℕ → ℝ) :
    orderedProductBudget N P L Ws Wc ≤ boundedElementaryProductBudget N L 5 :=
  orderedProductBudget_le_bounded_elementary hN (by decide) P L (primeCutoffCovered_five P) Ws Wc

theorem boundedTailProductBudget_le_previous (N L z : ℕ) (P : Finset ℕ) :
    boundedTailProductBudget N P L z ≤ wheelTailProductBudget N P L z := by
  have h := mul_le_mul_of_nonneg_left (boundedWheelSquareTail_le_previous z (Nat.sqrt N))
    (show 0 ≤ 2*(L : ℝ) by positivity)
  unfold boundedTailProductBudget wheelTailProductBudget
  linarith

theorem boundedElementaryProductBudget_le_previous (N L z : ℕ) :
    boundedElementaryProductBudget N L z ≤ wheelElementaryProductBudget N L z := by
  have h := mul_le_mul_of_nonneg_left (boundedWheelSquareTail_le_previous z (Nat.sqrt N))
    (show 0 ≤ 2*(L : ℝ) by positivity)
  have hc : (boundedWheelPrimeCount z (Nat.sqrt N) : ℝ) ≤ wheelPrimeCount (Nat.sqrt N) := by
    exact_mod_cast boundedWheelPrimeCount_le_previous z (Nat.sqrt N)
  unfold boundedElementaryProductBudget wheelElementaryProductBudget
  linarith

theorem boundedElementaryProductBudget_eq_common {N z : ℕ} (hz : 5 ≤ z)
    (hUz : Nat.sqrt N < z) (L : ℕ) :
    boundedElementaryProductBudget N L z = ((L : ℝ)/z+1)*(Real.log N/Real.log z) := by
  simp [boundedElementaryProductBudget,boundedWheelSquareTail_eq_zero hz hUz,
    boundedWheelPrimeCount_eq_zero hUz]

end SelbergCounting
end Goldbach

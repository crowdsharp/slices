import Goldbach.SixSquareWindow

/-! Six-wheel improvements to the proved elementary product-square deletion tails. -/
open scoped BigOperators
open Classical
noncomputable section
namespace Goldbach
namespace SelbergCounting

def wheelTailProductBudget (N : ℕ) (P : Finset ℕ) (L z : ℕ) : ℝ :=
  2*(L : ℝ)*wheelSquareTail z+
    2*((squarePrimeWindow N P).filter (fun q => ¬q ∣ N)).card+
    ((L : ℝ)/z+1)*(Real.log (∏ q ∈ (deletionPrimeWindow N P).filter (fun q => q ∣ N), q : ℕ)/Real.log z)

def wheelElementaryProductBudget (N L z : ℕ) : ℝ :=
  2*(L : ℝ)*wheelSquareTail z+2*wheelPrimeCount (Nat.sqrt N)+
    ((L : ℝ)/z+1)*(Real.log N/Real.log z)

theorem orderedProductBudget_le_wheel_tail {N z : ℕ} (hz : 5 ≤ z)
    (P : Finset ℕ) (L : ℕ) (hcover : PrimeCutoffCovered P z) (Ws Wc : ℕ → ℝ) :
    orderedProductBudget N P L Ws Wc ≤ wheelTailProductBudget N P L z := by
  have hs := finite_prime_square_wheel_cost_bound
    ((squarePrimeWindow N P).filter (fun q => ¬q ∣ N)) z L hz
    (fun q hq => (mem_deletionPrimeWindow.mp
      (squarePrimeWindow_subset N P (Finset.mem_filter.mp hq).1)).2.1)
    (fun q hq => deletionPrimeWindow_ge_cutoff hcover
      (squarePrimeWindow_subset N P (Finset.mem_filter.mp hq).1))
  have hc := prime_set_linear_cost_bound
    ((deletionPrimeWindow N P).filter (fun q => q ∣ N)) L (show 1 < z by omega)
    (fun q hq => (mem_deletionPrimeWindow.mp (Finset.mem_filter.mp hq).1).2.1)
    (fun _ hq => deletionPrimeWindow_ge_cutoff hcover (Finset.mem_filter.mp hq).1)
  exact (orderedProductBudget_le_bare_sums N L P Ws Wc).trans (add_le_add hs hc)

theorem wheelTailProductBudget_le_wheel_elementary {N z : ℕ} (hN : 0 < N) (hz : 5 ≤ z)
    (L : ℕ) (P : Finset ℕ) :
    wheelTailProductBudget N P L z ≤ wheelElementaryProductBudget N L z := by
  have hc := (Finset.card_filter_le (squarePrimeWindow N P) (fun q => ¬q ∣ N)).trans
    (squarePrimeWindow_card_le_wheel N P)
  have hcr : (((squarePrimeWindow N P).filter (fun q => ¬q ∣ N)).card : ℝ) ≤
      wheelPrimeCount (Nat.sqrt N) := by exact_mod_cast hc
  have hp := prime_divisor_product_log_le
    ((deletionPrimeWindow N P).filter (fun q => q ∣ N)) hN
    (fun q hq => (mem_deletionPrimeWindow.mp (Finset.mem_filter.mp hq).1).2.1)
    (fun _ hq => (Finset.mem_filter.mp hq).2)
  have hzlog : 0 ≤ Real.log (z : ℝ) := (Real.log_pos (by exact_mod_cast (show 1 < z by omega))).le
  have hc := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp hzlog)
    (show 0 ≤ (L : ℝ)/z+1 by positivity)
  unfold wheelTailProductBudget wheelElementaryProductBudget
  linarith

theorem orderedProductBudget_le_wheel_elementary {N z : ℕ} (hN : 0 < N) (hz : 5 ≤ z)
    (P : Finset ℕ) (L : ℕ) (hcover : PrimeCutoffCovered P z) (Ws Wc : ℕ → ℝ) :
    orderedProductBudget N P L Ws Wc ≤ wheelElementaryProductBudget N L z :=
  (orderedProductBudget_le_wheel_tail hz P L hcover Ws Wc).trans
    (wheelTailProductBudget_le_wheel_elementary hN hz L P)

/-- A universal cutoff-five form, even when no primes were pre-sieved. -/
theorem orderedProductBudget_le_wheel_elementary_five {N : ℕ} (hN : 0 < N)
    (P : Finset ℕ) (L : ℕ) (Ws Wc : ℕ → ℝ) :
    orderedProductBudget N P L Ws Wc ≤ wheelElementaryProductBudget N L 5 :=
  orderedProductBudget_le_wheel_elementary hN (by decide) P L (primeCutoffCovered_five P) Ws Wc

theorem wheelTailProductBudget_le_previous {z : ℕ} (hz : 5 ≤ z)
    (N L : ℕ) (P : Finset ℕ) :
    wheelTailProductBudget N P L z ≤ finiteTailProductBudget N P L z := by
  have h := mul_le_mul_of_nonneg_left (wheelSquareTail_le_odd z)
    (show 0 ≤ 2*(L : ℝ) by positivity)
  have hz5 : (5 : ℝ) ≤ z := by exact_mod_cast hz
  have he : 2*(L : ℝ)*(1/(2*((z : ℝ)-1))) = (L : ℝ)/((z : ℝ)-1) := by
    field_simp [show (z : ℝ)-1 ≠ 0 by linarith]
    ring
  rw [he] at h
  unfold wheelTailProductBudget finiteTailProductBudget
  linarith

theorem wheelElementaryProductBudget_le_previous {z : ℕ} (hz : 5 ≤ z) (N L : ℕ) :
    wheelElementaryProductBudget N L z ≤ elementaryProductBudget N L z := by
  have h := mul_le_mul_of_nonneg_left (wheelSquareTail_le_odd z)
    (show 0 ≤ 2*(L : ℝ) by positivity)
  have hz5 : (5 : ℝ) ≤ z := by exact_mod_cast hz
  have he : 2*(L : ℝ)*(1/(2*((z : ℝ)-1))) = (L : ℝ)/((z : ℝ)-1) := by
    field_simp [show (z : ℝ)-1 ≠ 0 by linarith]
    ring
  rw [he] at h
  have hc : (wheelPrimeCount (Nat.sqrt N) : ℝ) ≤ (Nat.sqrt N-4 : ℕ) := by
    exact_mod_cast wheelPrimeCount_le_integer (Nat.sqrt N)
  unfold wheelElementaryProductBudget elementaryProductBudget
  linarith

end SelbergCounting
end Goldbach

import Goldbach.LocalizedProductDeletion

/-! The finite-endpoint tail with the geometrically restricted common-prime set. -/
open scoped BigOperators
open Classical
noncomputable section
namespace Goldbach
namespace SelbergCounting

def localizedTailProductBudget (N c : ℕ) (P : Finset ℕ) (L z : ℕ) : ℝ :=
  2*(L : ℝ)*boundedWheelSquareTail z (Nat.sqrt N)+
    2*((squarePrimeWindow N P).filter (fun q => ¬q ∣ N)).card+
    ((L : ℝ)/z+1)*(Real.log (∏ q ∈ commonPrimeWindow N c P, q : ℕ)/Real.log z)

theorem localizedProductBudget_le_tail {N z : ℕ} (hz : 5 ≤ z) (c : ℕ)
    (P : Finset ℕ) (L : ℕ) (hcover : PrimeCutoffCovered P z) (Ws Wc : ℕ → ℝ) :
    localizedProductBudget N c P L Ws Wc ≤ localizedTailProductBudget N c P L z := by
  have hs := finite_prime_square_bounded_cost
    ((squarePrimeWindow N P).filter (fun q => ¬q ∣ N)) z (Nat.sqrt N) L hz
    (fun q hq => (mem_deletionPrimeWindow.mp
      (squarePrimeWindow_subset N P (Finset.mem_filter.mp hq).1)).2.1)
    (fun q hq => deletionPrimeWindow_ge_cutoff hcover
      (squarePrimeWindow_subset N P (Finset.mem_filter.mp hq).1))
    (fun _ hq => Nat.le_sqrt'.mpr (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2)
  have hc := prime_set_linear_cost_bound (commonPrimeWindow N c P) L (show 1 < z by omega)
    (fun q hq => (mem_deletionPrimeWindow.mp (commonPrimeWindow_subset N c P hq)).2.1)
    (fun _ hq => deletionPrimeWindow_ge_cutoff hcover (commonPrimeWindow_subset N c P hq))
  exact (localizedProductBudget_le_bare_sums N c L P Ws Wc).trans (add_le_add hs hc)

theorem localizedTailProductBudget_le_previous {z : ℕ} (hz : 5 ≤ z)
    (N c L : ℕ) (P : Finset ℕ) :
    localizedTailProductBudget N c P L z ≤ boundedTailProductBudget N P L z := by
  have hlog := commonPrimeWindow_product_log_le N c P
  have hzlog : 0 ≤ Real.log (z : ℝ) := (Real.log_pos (by exact_mod_cast (show 1 < z by omega))).le
  have h := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hlog hzlog)
    (show 0 ≤ (L : ℝ)/z+1 by positivity)
  unfold localizedTailProductBudget boundedTailProductBudget
  linarith

theorem localizedTailProductBudget_of_prime {N c : ℕ} (hN : N.Prime) (hc : 1 ≤ c)
    (P : Finset ℕ) (L z : ℕ) :
    localizedTailProductBudget N c P L z = 2*(L : ℝ)*boundedWheelSquareTail z (Nat.sqrt N)+
      2*((squarePrimeWindow N P).filter (fun q => ¬q ∣ N)).card := by
  simp [localizedTailProductBudget,commonPrimeWindow_eq_empty_of_prime hN hc P]

theorem localizedTailProductBudget_eq_zero_of_prime_cutoff {N c z : ℕ}
    (hN : N.Prime) (hc : 1 ≤ c) (hz : 5 ≤ z) (P : Finset ℕ)
    (hcover : PrimeCutoffCovered P z) (hUz : Nat.sqrt N < z) (L : ℕ) :
    localizedTailProductBudget N c P L z = 0 := by
  rw [localizedTailProductBudget_of_prime hN hc P L z,
    squarePrimeWindow_eq_empty_of_cutoff P hcover hUz, boundedWheelSquareTail_eq_zero hz hUz]
  simp

end SelbergCounting
end Goldbach

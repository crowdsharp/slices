import Goldbach.PrimeDivisorBudget

/-! Explicit elementary tails for the ordered product-square deletion budget. -/
open scoped BigOperators
open Classical
noncomputable section
namespace Goldbach
namespace SelbergCounting

/-- The sieve covers every eligible prime strictly below the cutoff. -/
def PrimeCutoffCovered (P : Finset ℕ) (z : ℕ) : Prop :=
  ∀ q, q.Prime → 5 ≤ q → q < z → q ∈ P

theorem deletionPrimeWindow_ge_cutoff {N z : ℕ} {P : Finset ℕ}
    (hcover : PrimeCutoffCovered P z) {q : ℕ} (hq : q ∈ deletionPrimeWindow N P) :
    z ≤ q := by
  obtain ⟨_,hp,h5,hn⟩ := mem_deletionPrimeWindow.mp hq
  by_contra h
  exact hn (hcover q hp h5 (by omega))

theorem primeCutoffCovered_five (P : Finset ℕ) : PrimeCutoffCovered P 5 := by
  intro q _ h5 hlt
  omega

theorem squarePrimeWindow_card_le_sqrt (N : ℕ) (P : Finset ℕ) :
    (squarePrimeWindow N P).card ≤ Nat.sqrt N-4 := by
  have hsub : squarePrimeWindow N P ⊆ Finset.Icc 5 (Nat.sqrt N) := by
    intro q hq
    obtain ⟨hQ,hsq⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_Icc.mpr ⟨(mem_deletionPrimeWindow.mp hQ).2.2.1,
      Nat.le_sqrt'.mpr hsq⟩
  have h := Finset.card_le_card hsub
  rw [Nat.card_Icc] at h
  omega

def finiteTailProductBudget (N : ℕ) (P : Finset ℕ) (L z : ℕ) : ℝ :=
  (L : ℝ)/((z : ℝ)-1)+
    2*((squarePrimeWindow N P).filter (fun q => ¬q ∣ N)).card+
    ((L : ℝ)/z+1)*(Real.log (∏ q ∈ (deletionPrimeWindow N P).filter (fun q => q ∣ N), q : ℕ)/Real.log z)

def elementaryProductBudget (N L z : ℕ) : ℝ :=
  (L : ℝ)/((z : ℝ)-1)+2*(Nat.sqrt N-4 : ℕ)+
    ((L : ℝ)/z+1)*(Real.log N/Real.log z)

theorem orderedProductBudget_le_finite_tail {N z : ℕ} (hz : 3 ≤ z)
    (P : Finset ℕ) (L : ℕ) (hcover : PrimeCutoffCovered P z) (Ws Wc : ℕ → ℝ) :
    orderedProductBudget N P L Ws Wc ≤ finiteTailProductBudget N P L z := by
  have hs := finite_prime_square_cost_bound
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

theorem finiteTailProductBudget_le_elementary {N z : ℕ} (hN : 0 < N) (hz : 3 ≤ z)
    (L : ℕ) (P : Finset ℕ) :
    finiteTailProductBudget N P L z ≤ elementaryProductBudget N L z := by
  have hc := (Finset.card_filter_le (squarePrimeWindow N P) (fun q => ¬q ∣ N)).trans
    (squarePrimeWindow_card_le_sqrt N P)
  have hcr : (((squarePrimeWindow N P).filter (fun q => ¬q ∣ N)).card : ℝ) ≤
      (Nat.sqrt N-4 : ℕ) := by exact_mod_cast hc
  have hp := prime_divisor_product_log_le
    ((deletionPrimeWindow N P).filter (fun q => q ∣ N)) hN
    (fun q hq => (mem_deletionPrimeWindow.mp (Finset.mem_filter.mp hq).1).2.1)
    (fun _ hq => (Finset.mem_filter.mp hq).2)
  have hzlog : 0 ≤ Real.log (z : ℝ) := (Real.log_pos (by exact_mod_cast (show 1 < z by omega))).le
  have hc := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp hzlog)
    (show 0 ≤ (L : ℝ)/z+1 by positivity)
  unfold finiteTailProductBudget elementaryProductBudget
  linarith

theorem orderedProductBudget_le_elementary {N z : ℕ} (hN : 0 < N) (hz : 3 ≤ z)
    (P : Finset ℕ) (L : ℕ) (hcover : PrimeCutoffCovered P z) (Ws Wc : ℕ → ℝ) :
    orderedProductBudget N P L Ws Wc ≤ elementaryProductBudget N L z :=
  (orderedProductBudget_le_finite_tail hz P L hcover Ws Wc).trans
    (finiteTailProductBudget_le_elementary hN hz L P)

/-- A universal cutoff-five form, even when no primes were pre-sieved. -/
theorem orderedProductBudget_le_elementary_five {N : ℕ} (hN : 0 < N)
    (P : Finset ℕ) (L : ℕ) (Ws Wc : ℕ → ℝ) :
    orderedProductBudget N P L Ws Wc ≤ elementaryProductBudget N L 5 :=
  orderedProductBudget_le_elementary hN (by decide) P L (primeCutoffCovered_five P) Ws Wc

end SelbergCounting
end Goldbach

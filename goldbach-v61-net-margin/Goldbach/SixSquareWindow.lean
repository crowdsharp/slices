import Goldbach.SixResidueTails

/-! Elementary cardinality bounds for possible square-dividing primes. -/
open scoped BigOperators
open Classical
noncomputable section
namespace Goldbach
namespace SelbergCounting

def wheelPrimeCount (U : ℕ) : ℕ := (U-1)/6+(U+1)/6

theorem finite_six_one_card_le (Q : Finset ℕ) (U : ℕ)
    (h5 : ∀ q ∈ Q, 5 ≤ q) (hU : ∀ q ∈ Q, q ≤ U)
    (hres : ∀ q ∈ Q, q % 6 = 1) : Q.card ≤ (U-1)/6 := by
  have h := Finset.card_le_card_of_injOn (s := Q) (t := Finset.Icc 1 ((U-1)/6))
    (fun q => q/6) (fun q hq => by
      have := h5 q hq
      have := hU q hq
      have := hres q hq
      apply Finset.mem_Icc.mpr
      constructor <;> (dsimp only; omega))
    (by intro p hp q hq he; dsimp only at he; have := hres p hp; have := hres q hq; omega)
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using h

theorem finite_six_five_card_le (Q : Finset ℕ) (U : ℕ)
    (hU : ∀ q ∈ Q, q ≤ U) (hres : ∀ q ∈ Q, q % 6 = 5) :
    Q.card ≤ (U+1)/6 := by
  have h := Finset.card_le_card_of_injOn (s := Q) (t := Finset.range ((U+1)/6))
    (fun q => q/6) (fun q hq => by
      have := hU q hq
      have := hres q hq
      apply Finset.mem_range.mpr
      dsimp only
      omega)
    (by intro p hp q hq he; dsimp only at he; have := hres p hp; have := hres q hq; omega)
  simpa only [Finset.card_range] using h

theorem finite_prime_card_le_wheel (Q : Finset ℕ) (U : ℕ)
    (hQ : ∀ q ∈ Q, q.Prime) (h5 : ∀ q ∈ Q, 5 ≤ q) (hU : ∀ q ∈ Q, q ≤ U) :
    Q.card ≤ wheelPrimeCount U := by
  have h1 := finite_six_one_card_le (Q.filter (fun q => q % 6 = 1)) U
    (fun q hq => h5 q (Finset.mem_filter.mp hq).1)
    (fun q hq => hU q (Finset.mem_filter.mp hq).1)
    (fun _ hq => (Finset.mem_filter.mp hq).2)
  have hf := finite_six_five_card_le (Q.filter (fun q => ¬q % 6 = 1)) U
    (fun q hq => hU q (Finset.mem_filter.mp hq).1)
    (fun q hq => (prime_mod_six_one_or_five (hQ q (Finset.mem_filter.mp hq).1)
      (h5 q (Finset.mem_filter.mp hq).1)).resolve_left (Finset.mem_filter.mp hq).2)
  have he := Finset.filter_card_add_filter_neg_card_eq_card (s := Q) (fun q => q % 6 = 1)
  unfold wheelPrimeCount
  omega

theorem wheelPrimeCount_le_integer (U : ℕ) : wheelPrimeCount U ≤ U-4 := by
  unfold wheelPrimeCount
  omega

theorem squarePrimeWindow_card_le_wheel (N : ℕ) (P : Finset ℕ) :
    (squarePrimeWindow N P).card ≤ wheelPrimeCount (Nat.sqrt N) := by
  apply finite_prime_card_le_wheel
  · intro q hq
    exact (mem_deletionPrimeWindow.mp (squarePrimeWindow_subset N P hq)).2.1
  · intro q hq
    exact (mem_deletionPrimeWindow.mp (squarePrimeWindow_subset N P hq)).2.2.1
  · intro q hq
    exact Nat.le_sqrt'.mpr (Finset.mem_filter.mp hq).2

end SelbergCounting
end Goldbach

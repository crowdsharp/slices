import Subcubic.OddBoardQuotients
import Subcubic.PublishedPrimeSetSieve

/-! The odd-board instantiation of the linear sieve, with the proved
4D/9+8/9 remainder. No squarefree-counting input from outside Lean is used. -/
namespace Subcubic
open Oppermann
open scoped BigOperators

theorem odd_prime_remainder_card_bound {z D : ℝ} (hD : 1 ≤ D) :
    ((primeSetRemainderDivisors oddPrimeUniverse z D).card : ℝ) ≤ (4/9 : ℝ)*D+8/9 := by
  have hs : primeSetRemainderDivisors oddPrimeUniverse z D ⊆ oddSquarefreeUpTo D := by
    intro d hd
    exact (mem_oddSquarefreeUpTo (by linarith : 0 ≤ D)).mpr (odd_prime_remainder_properties hd)
  exact (show ((primeSetRemainderDivisors oddPrimeUniverse z D).card : ℝ) ≤
    (oddSquarefreeUpTo D).card by exact_mod_cast Finset.card_le_card hs).trans
      (oddSquarefreeUpTo_card_bound hD)

theorem oddBoard_linear_basic_remainder {z D : ℝ} (hD : 1 ≤ D) (m K : ℕ) :
    (∑ d ∈ primeSetRemainderDivisors oddPrimeUniverse z D,
      |basicRemainder (oddBoard m K) d|) ≤ (4/9 : ℝ)*D+8/9 := by
  simpa only [basicRemainder, oddBoard_card] using
    oddBoard_squarefree_remainder_sum hD (fun _ hd => odd_prime_remainder_properties hd) m K

theorem oddBoard_linear_divisible_remainder {p : ℕ} (hp : p.Prime) (hpo : Odd p)
    {z D : ℝ} (hzp : z ≤ p) (hD : 1 ≤ D) (m K : ℕ) :
    (∑ d ∈ primeSetRemainderDivisors oddPrimeUniverse z D,
      |basicRemainder (divisibleSet (oddBoard m K) p) d|) ≤ (4/9 : ℝ)*D+8/9 := by
  calc
    _ ≤ ∑ _d ∈ primeSetRemainderDivisors oddPrimeUniverse z D, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      exact (oddBoard_basicRemainder_divisible_lt_one hpo
        (odd_prime_remainder_properties hd).2.2.1
        (prime_coprime_primeSet_remainder hp hzp hd) m K).le
    _ = ((primeSetRemainderDivisors oddPrimeUniverse z D).card : ℝ) := by simp
    _ ≤ _ := odd_prime_remainder_card_bound hD

theorem oddBoard_linear_lower {f C₂ : ℝ → ℝ}
    (hlower : PublishedPrimeSetLowerInput f C₂) (m K : ℕ) (hK : 0 < K)
    {z D ε : ℝ} (hz : 2 < z) (hD : z^2 ≤ D)
    (hε : 0 < ε) (hεmax : ε ≤ 1/74)
    (hadm : PrimeSetAdmissibleAt oddPrimeUniverse ∅ ε z) :
    (K : ℝ)*(2*sieveDensity z) *
      (f (Real.log D/Real.log z)-ε*C₂ ε*Real.exp 2*sieveH (Real.log D/Real.log z)) -
      ((4/9 : ℝ)*D+8/9) < (siftedSet (oddBoard m K) z).card := by
  have hne : (oddBoard m K).Nonempty := Finset.card_pos.mp (by rwa [oddBoard_card])
  have hs := odd_prime_lower_from_published hlower hne
    (fun _ ha => oddBoard_mem_positive ha) (fun _ ha => oddBoard_mem_odd ha)
    hz hD hε hεmax hadm
  have hr := oddBoard_linear_basic_remainder (z := z) (by nlinarith : 1 ≤ D) m K
  rw [oddBoard_card] at hs
  linarith only [hs,hr]

/-- Regimes I and II, with their exact secondary +1 contribution. -/
theorem oddBoard_linear_upper {F C₁ : ℝ → ℝ}
    (hupper : PublishedPrimeSetUpperInput F C₁) (m K : ℕ)
    {p : ℕ} (hp : p.Prime) (hpo : Odd p)
    {z D ε : ℝ} (hz : 2 < z) (hzp : z ≤ p) (hD : z ≤ D)
    (hε : 0 < ε) (hεmax : ε ≤ 1/74)
    (hadm : PrimeSetAdmissibleAt oddPrimeUniverse ∅ ε z)
    (hkernel : 0 ≤ F (Real.log D/Real.log z)+ε*C₁ ε*Real.exp 2*sieveH (Real.log D/Real.log z)) :
    ((siftedSet (divisibleSet (oddBoard m K) p) z).card : ℝ) ≤
      ((K : ℝ)/p+1)*(2*sieveDensity z) *
        (F (Real.log D/Real.log z)+ε*C₁ ε*Real.exp 2*sieveH (Real.log D/Real.log z)) +
      ((4/9 : ℝ)*D+8/9) := by
  have hs := odd_prime_upper_from_published hupper (A := divisibleSet (oddBoard m K) p)
    (fun _ ha => oddBoard_mem_positive (Finset.mem_filter.mp ha).1)
    (fun _ ha => oddBoard_mem_odd (Finset.mem_filter.mp ha).1) hz hD hε hεmax hadm
  have hr := oddBoard_linear_divisible_remainder hp hpo hzp (by linarith : 1 ≤ D) m K
  have hc := oddBoard_divisibility_upper hpo m K
  have hm := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc.le
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sieveDensity_pos z).le)) hkernel
  exact hs.trans (add_le_add hm hr)

theorem powerOddInterval_linear_lower {f C₂ : ℝ → ℝ}
    (hlower : PublishedPrimeSetLowerInput f C₂)
    {x β : ℝ} (hx : 1 ≤ x) (hβlo : (247/100 : ℝ) ≤ β) (hβhi : β ≤ 5/2)
    (hX : (132*10^40 : ℝ) ≤ x^β)
    {Z z D ε : ℝ} (hpartial : PartialMertensInput Z ε) (hZ : 3 < Z) (hz : Z ≤ z)
    (hD : z^2 ≤ D) (hε : 0 < ε) (hεmax : ε ≤ 1/74) :
    ((powerOddInterval β x).card : ℝ)*(2*sieveDensity z) *
      (f (Real.log D/Real.log z)-ε*C₂ ε*Real.exp 2*sieveH (Real.log D/Real.log z)) -
      ((4/9 : ℝ)*D+8/9) < (siftedSet (powerOddInterval β x) z).card := by
  have hK := Finset.card_pos.mpr (powerOddInterval_nonempty hx hβlo hβhi hX)
  rw [powerOddInterval_eq_board hx hβlo hβhi hX, oddBoard_card] at hK ⊢
  exact oddBoard_linear_lower hlower _ _ hK (by linarith) hD hε hεmax
    (odd_prime_admissible_of_partial_mertens hpartial hZ hε.le hz)

theorem powerOddInterval_linear_upper {F C₁ : ℝ → ℝ}
    (hupper : PublishedPrimeSetUpperInput F C₁)
    {x β : ℝ} (hx : 1 ≤ x) (hβlo : (247/100 : ℝ) ≤ β) (hβhi : β ≤ 5/2)
    (hX : (132*10^40 : ℝ) ≤ x^β) {p : ℕ} (hp : p.Prime)
    {Z z D ε : ℝ} (hpartial : PartialMertensInput Z ε) (hZ : 3 < Z) (hz : Z ≤ z)
    (hzp : z ≤ p) (hD : z ≤ D) (hε : 0 < ε) (hεmax : ε ≤ 1/74)
    (hkernel : 0 ≤ F (Real.log D/Real.log z)+ε*C₁ ε*Real.exp 2*sieveH (Real.log D/Real.log z)) :
    ((siftedSet (divisibleSet (powerOddInterval β x) p) z).card : ℝ) ≤
      (((powerOddInterval β x).card : ℝ)/p+1)*(2*sieveDensity z) *
        (F (Real.log D/Real.log z)+ε*C₁ ε*Real.exp 2*sieveH (Real.log D/Real.log z)) +
      ((4/9 : ℝ)*D+8/9) := by
  have hp2 : p ≠ 2 := by intro he; subst p; norm_num at hzp; linarith
  have hpo := Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hp2)
  rw [powerOddInterval_eq_board hx hβlo hβhi hX, oddBoard_card]
  exact oddBoard_linear_upper hupper _ _ hp hpo (by linarith) hzp hD hε hεmax
    (odd_prime_admissible_of_partial_mertens hpartial hZ hε.le hz) hkernel

end Subcubic

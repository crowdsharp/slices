import Subcubic.SievePrimeSets

/-! Explicit external inputs: Bordignon--Johnston--Starichkova,
arXiv:2207.09452v6, Theorem 6, equations (3)--(11), pp.4--5.
These are the finite indicator-sequence, g(d)=1/d specialization of that
published theorem, for an arbitrary sifting-prime universe. They are theorem
arguments, not axioms. In particular, no odd-board remainder estimate or
novel window inequality is part of either external input. -/
namespace Subcubic
open Oppermann
open scoped BigOperators

def PublishedPrimeSetUpperInput (F C₁ : ℝ → ℝ) : Prop :=
  ∀ (P : Set ℕ) (B Q : Finset ℕ) (z D ε : ℝ),
  B.Nonempty → (∀ b ∈ B, 0 < b) → (∀ q ∈ Q, q.Prime ∧ q ∈ P) →
  2 ≤ z → z ≤ D → 0 < ε → ε ≤ 1/74 → PrimeSetAdmissibleAt P Q ε z →
  ((primeSetSifted P B z).card : ℝ) < (B.card : ℝ)*primeSetDensity P z *
    (F (Real.log D/Real.log z)+ε*C₁ ε*Real.exp 2*sieveH (Real.log D/Real.log z)) +
    ∑ d ∈ primeSetRemainderDivisors P z (exceptionalProduct Q*D), |basicRemainder B d|

def PublishedPrimeSetLowerInput (f C₂ : ℝ → ℝ) : Prop :=
  ∀ (P : Set ℕ) (B Q : Finset ℕ) (z D ε : ℝ),
  B.Nonempty → (∀ b ∈ B, 0 < b) → (∀ q ∈ Q, q.Prime ∧ q ∈ P) →
  2 ≤ z → z^2 ≤ D → 0 < ε → ε ≤ 1/74 → PrimeSetAdmissibleAt P Q ε z →
  (B.card : ℝ)*primeSetDensity P z *
    (f (Real.log D/Real.log z)-ε*C₂ ε*Real.exp 2*sieveH (Real.log D/Real.log z)) -
    (∑ d ∈ primeSetRemainderDivisors P z (exceptionalProduct Q*D), |basicRemainder B d|) <
    (primeSetSifted P B z).card

theorem exceptionalProduct_empty : exceptionalProduct ∅ = 1 := by
  simp [exceptionalProduct]

/-- Non-strict local upper bound includes the empty sequence. -/
theorem odd_prime_upper_from_published {F C₁ : ℝ → ℝ}
    (hupper : PublishedPrimeSetUpperInput F C₁)
    {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a) (hodd : ∀ a ∈ A, Odd a)
    {z D ε : ℝ} (hz : 2 < z) (hD : z ≤ D)
    (hε : 0 < ε) (hεmax : ε ≤ 1/74)
    (hadm : PrimeSetAdmissibleAt oddPrimeUniverse ∅ ε z) :
    ((siftedSet A z).card : ℝ) ≤ (A.card : ℝ)*(2*sieveDensity z) *
      (F (Real.log D/Real.log z)+ε*C₁ ε*Real.exp 2*sieveH (Real.log D/Real.log z)) +
      ∑ d ∈ primeSetRemainderDivisors oddPrimeUniverse z D, |basicRemainder A d| := by
  by_cases hne : A.Nonempty
  · have h := hupper oddPrimeUniverse A ∅ z D ε hne hpos (by simp) hz.le hD hε hεmax hadm
    rw [exceptionalProduct_empty, one_mul, odd_prime_density_twice hz,
      odd_prime_sifted_eq hodd] at h
    exact h.le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    simp [siftedSet, basicRemainder, divisibleSet]

theorem odd_prime_lower_from_published {f C₂ : ℝ → ℝ}
    (hlower : PublishedPrimeSetLowerInput f C₂)
    {A : Finset ℕ} (hne : A.Nonempty)
    (hpos : ∀ a ∈ A, 0 < a) (hodd : ∀ a ∈ A, Odd a)
    {z D ε : ℝ} (hz : 2 < z) (hD : z^2 ≤ D)
    (hε : 0 < ε) (hεmax : ε ≤ 1/74)
    (hadm : PrimeSetAdmissibleAt oddPrimeUniverse ∅ ε z) :
    (A.card : ℝ)*(2*sieveDensity z) *
      (f (Real.log D/Real.log z)-ε*C₂ ε*Real.exp 2*sieveH (Real.log D/Real.log z)) -
      (∑ d ∈ primeSetRemainderDivisors oddPrimeUniverse z D, |basicRemainder A d|) <
      (siftedSet A z).card := by
  have h := hlower oddPrimeUniverse A ∅ z D ε hne hpos (by simp) hz.le hD hε hεmax hadm
  simpa only [exceptionalProduct_empty, one_mul, odd_prime_density_twice hz,
    odd_prime_sifted_eq hodd] using h

theorem odd_prime_mertens_upper {γ z : ℝ} (hM : MertensUpperInput γ) (hz : 2 < z) :
    primeSetDensity oddPrimeUniverse z <
      2*(Real.exp (-γ)/Real.log z*mertensCorrection z) := by
  rw [odd_prime_density_twice hz]
  exact mul_lt_mul_of_pos_left (hM z (by linarith)) (by norm_num)

theorem odd_prime_mertens_lower {γ z : ℝ} (hM : MertensLowerInput γ) (hz : 285 ≤ z) :
    2*(Real.exp (-γ)/Real.log z*(1-1/(2*(Real.log z)^2))) <
      primeSetDensity oddPrimeUniverse z := by
  rw [odd_prime_density_twice (by linarith : 2 < z)]
  exact mul_lt_mul_of_pos_left (hM z hz) (by norm_num)

end Subcubic

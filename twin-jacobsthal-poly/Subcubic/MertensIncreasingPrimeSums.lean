import Subcubic.IncreasingPrimeSums
import Subcubic.MertensReciprocalBounds

/-! Increasing weights with a single constant Mertens error. -/
namespace Subcubic
open Oppermann AbelTail
open scoped BigOperators

theorem mertens_increasing_weighted_prime_bound
    {Z ε : ℝ} (hmertens : PartialMertensInput Z ε) (hε : 0 ≤ ε)
    {a b : ℝ} (hZ : Z ≤ a) (ha : 3 ≤ a) (hab : a ≤ b)
    (hnonprime : ∀ p : ℕ, p.Prime → (p : ℝ) ≠ a)
    {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hpos : ∀ t ∈ Set.Icc a b, 0 ≤ f' t) :
    (∑ p ∈ primeWindow a b, f p / p) ≤
      (∫ t in a..b, f t / (t * Real.log t)) +
        ε * f b := by
  have ha0 : 0 ≤ a := by linarith
  have ha1 : 1 < a := by linarith
  have ht : ∀ t ∈ Set.Icc a b,
      partialSum (truncatedPrimeReciprocal b) b -
        partialSum (truncatedPrimeReciprocal b) t ≤
          Real.log (Real.log b) - Real.log (Real.log t) + ε := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with htb | rfl
    · exact (truncated_prime_tail_le (ha0.trans ht.1) htb.le).trans
        (mertens_reciprocal_prime_sum hmertens hε (hZ.trans hab) (ha.trans ht.1) htb).le
    · simp only [sub_self, zero_add]
      exact hε
  have h := weighted_sum_le_of_tail_bound (truncatedPrimeReciprocal b) ha0 hab hf
    (fun t ht => hasDerivAt_logLog (ha1.trans_le ht.1)) hf'
    (continuousOn_logDensity ha1) hfa hfb hpos ht
  rw [weighted_prime_sum_of_nonprime_endpoint ha0 hab hnonprime] at h
  simpa only [logDensity, mul_one_div, mul_comm (f b)] using h

end Subcubic

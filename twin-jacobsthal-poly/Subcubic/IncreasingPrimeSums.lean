import Subcubic.AbelTail
import Oppermann.WeightedPrimeSums

/-! Increasing prime weights from the existing interval reciprocal-prime
input. The finite board excludes its upper endpoint throughout. -/
namespace Subcubic
open Oppermann AbelTail
open scoped BigOperators

noncomputable def truncatedPrimeReciprocal (b : ℝ) (n : ℕ) : ℝ :=
  if n.Prime ∧ (n : ℝ) < b then 1 / (n : ℝ) else 0

theorem weighted_truncated_prime_sum {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (f : ℝ → ℝ) :
    (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f n * truncatedPrimeReciprocal b n) =
      ∑ p ∈ (primeWindow a b).filter (fun p : ℕ => a < (p : ℝ)), f p / p := by
  classical
  have he : (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter
      (fun n : ℕ => n.Prime ∧ (n : ℝ) < b) =
      (primeWindow a b).filter (fun p : ℕ => a < (p : ℝ)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Ioc, mem_primeWindow]
    constructor
    · rintro ⟨⟨hpa, hpb⟩, hp, hpb'⟩
      have hpa' := (Nat.floor_lt ha).mp hpa
      exact ⟨⟨hp, hpa'.le, hpb'⟩, hpa'⟩
    · rintro ⟨⟨hp, hpa, hpb⟩, hpa'⟩
      exact ⟨⟨(Nat.floor_lt ha).mpr hpa',
        (Nat.le_floor_iff (ha.trans hab)).mpr hpb.le⟩, hp, hpb⟩
  simp only [truncatedPrimeReciprocal, mul_ite, mul_zero, mul_one_div]
  rw [← Finset.sum_filter, he]

theorem truncated_prime_tail_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    partialSum (truncatedPrimeReciprocal b) b -
      partialSum (truncatedPrimeReciprocal b) a ≤
        ∑ p ∈ primeWindow a b, 1 / (p : ℝ) := by
  classical
  rw [partialSum_sub _ hab]
  have he := weighted_truncated_prime_sum ha hab (fun _ => 1)
  simp only [one_mul] at he
  rw [he]
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
  intro p hp hnot
  positivity

theorem weighted_prime_sum_of_nonprime_endpoint {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hnonprime : ∀ p : ℕ, p.Prime → (p : ℝ) ≠ a) (f : ℝ → ℝ) :
    (∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f n * truncatedPrimeReciprocal b n) =
      ∑ p ∈ primeWindow a b, f p / p := by
  classical
  rw [weighted_truncated_prime_sum ha hab]
  congr 1
  apply Finset.filter_eq_self.mpr
  intro p hp
  have h := mem_primeWindow.mp hp
  exact lt_of_le_of_ne h.2.1 (Ne.symm (hnonprime p h.1))

/-- The needed increasing-weight counterpart of the existing decreasing-weight
interface. It is derived from ReciprocalPrimeInput alone. -/
theorem increasing_weighted_prime_bound
    (hprime : ReciprocalPrimeInput) {a b : ℝ} (ha : 1000 < a) (hab : a ≤ b)
    (hnonprime : ∀ p : ℕ, p.Prime → (p : ℝ) ≠ a)
    {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc a b, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Set.Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hpos : ∀ t ∈ Set.Icc a b, 0 ≤ f' t) :
    (∑ p ∈ primeWindow a b, f p / p) ≤
      (∫ t in a..b, f t / (t * Real.log t)) +
        5 / (Real.log a)^3 * f b := by
  have ha0 : 0 ≤ a := by linarith
  have ha1 : 1 < a := by linarith
  have ht : ∀ t ∈ Set.Icc a b,
      partialSum (truncatedPrimeReciprocal b) b -
        partialSum (truncatedPrimeReciprocal b) t ≤
          Real.log (Real.log b) - Real.log (Real.log t) + 5 / (Real.log a)^3 := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with htb | rfl
    · exact (truncated_prime_tail_le (ha0.trans ht.1) htb.le).trans
        (reciprocal_prime_uniform_error hprime ha ht.1 htb (le_refl b))
    · simp only [sub_self, zero_add]
      exact div_nonneg (by norm_num) (pow_nonneg (Real.log_pos ha1).le 3)
  have h := weighted_sum_le_of_tail_bound (truncatedPrimeReciprocal b) ha0 hab hf
    (fun t ht => hasDerivAt_logLog (ha1.trans_le ht.1)) hf'
    (continuousOn_logDensity ha1) hfa hfb hpos ht
  rw [weighted_prime_sum_of_nonprime_endpoint ha0 hab hnonprime] at h
  simpa only [logDensity, mul_one_div, mul_comm (f b)] using h

end Subcubic

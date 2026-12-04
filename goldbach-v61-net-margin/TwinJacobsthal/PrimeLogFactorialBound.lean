import TwinJacobsthal.SieveProductExamples
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Prime.Factorial

open scoped BigOperators
namespace TwinJacobsthal
noncomputable section

theorem div_le_factorization_factorial (N : ℕ) {p : ℕ} (hp : p.Prime) :
    N / p ≤ (N.factorial).factorization p := by
  letI : Fact p.Prime := ⟨hp⟩
  rw [Nat.factorization_def _ hp, ← padicValNat_mul_div_factorial N,
    padicValNat_factorial_mul]
  omega

theorem real_half_div_le_nat_div {N p : ℕ} (hp : 0 < p) (hNp : p ≤ N) :
    (N : ℝ) / (2 * p) ≤ (N / p : ℕ) := by
  have hq : 1 ≤ N / p := Nat.div_pos hNp hp
  have hm := Nat.mod_lt N hp
  have he := Nat.div_add_mod N p
  have hn : N ≤ 2 * (N / p) * p := by nlinarith
  have hn' : (N : ℝ) ≤ 2 * (N / p : ℕ) * p := by exact_mod_cast hn
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * p)).mpr
  nlinarith

theorem log_factorial_le (N : ℕ) :
    Real.log (N.factorial : ℝ) ≤ (N : ℝ) * Real.log N := by
  have h := Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
    (show (N.factorial : ℝ) ≤ (N ^ N : ℕ) by exact_mod_cast Nat.factorial_le_pow N)
  simpa only [Nat.cast_pow, Real.log_pow] using h

/-- Counting the first occurrence of every prime in the factorial is enough. -/
theorem prime_log_div_sum_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ p ∈ (N + 1).primesBelow, Real.log (p : ℝ) / p) ≤ 2 * Real.log N := by
  let S := (N + 1).primesBelow
  have hs : (N.factorial).factorization.support ⊆ S := by
    intro p hp
    have hd := Nat.mem_primeFactors.mp (show p ∈ (N.factorial).primeFactors from hp)
    exact Nat.mem_primesBelow.mpr ⟨by have := hd.1.dvd_factorial.mp hd.2.1; omega, hd.1⟩
  have he : Real.log (N.factorial : ℝ) =
      ∑ p ∈ S, ((N.factorial).factorization p : ℝ) * Real.log p := by
    rw [Real.log_nat_eq_sum_factorization]
    exact Finsupp.sum_of_support_subset _ hs _ (by intro p; simp)
  have hf : (N : ℝ) / 2 * (∑ p ∈ S, Real.log (p : ℝ) / p) ≤
      Real.log (N.factorial : ℝ) := by
    rw [he, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hd := Nat.mem_primesBelow.mp hp
    have hpn : p ≤ N := by omega
    have hlog := Real.log_nonneg (show (1 : ℝ) ≤ p by exact_mod_cast hd.2.one_lt.le)
    have hm : (N : ℝ) / (2 * p) ≤ ((N.factorial).factorization p : ℝ) :=
      (real_half_div_le_nat_div hd.2.pos hpn).trans
      (by exact_mod_cast div_le_factorization_factorial N hd.2)
    convert mul_le_mul_of_nonneg_right hm hlog using 1
    ring
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hu := log_factorial_le N
  change (∑ p ∈ S, Real.log (p : ℝ) / p) ≤ 2 * Real.log N
  nlinarith

/-- Uniform logarithmic control of the derivative of the finite prime product. -/
theorem prime_log_pred_sum_le {N : ℕ} (hN : 1 ≤ N) :
    (∑ p ∈ (N + 1).primesBelow, Real.log (p : ℝ) / ((p : ℝ) - 1)) ≤ 4 * Real.log N := by
  have hs : (∑ p ∈ (N + 1).primesBelow, Real.log (p : ℝ) / ((p : ℝ) - 1)) ≤
      2 * ∑ p ∈ (N + 1).primesBelow, Real.log (p : ℝ) / p := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hn : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesBelow.mp hp).2.two_le
    have hl : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  linarith [prime_log_div_sum_le hN]

end
end TwinJacobsthal

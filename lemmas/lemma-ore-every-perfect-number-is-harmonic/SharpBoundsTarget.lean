/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_ore_every_perfect_number_is_harmonic/ -/

import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Ore's Reduction Theorem (Every Perfect Number n > 1 Has Integer Divisor Harmonic Mean σ(n) | n · τ(n)) (`lemma-ore-every-perfect-number-is-harmonic`): If σ(n) = 2n (n > 1), then n cannot be a perfect square m² (for odd m², σ(m²) is odd ≠ 2n; for even 2^{2e}u², σ(2^{2e}) = 2^{2e+1}−1 is odd so σ(n) is odd!), hence n has a non-self-paired divisor d ≠ n/d making τ(n) even, so 2n = σ(n) | n · τ(n)! -/
def lemma_ore_every_perfect_number_is_harmonic_spec : Prop :=
  ∀ n : ℕ, 1 < n →
    (∑ d ∈ Nat.divisors n, d) = 2 * n →
    (∑ d ∈ Nat.divisors n, d) ∣ (n * (Nat.divisors n).card)

private theorem geom_parity (p k : ℕ) :
    (∑ i ∈ Finset.range (k+1), p^i) % 2 =
      if p % 2 = 0 then 1 else (k+1)%2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod]
    by_cases hp : p % 2 = 0
    · simp [hp]
    · have hh : p % 2 = 1 := by omega
      simp [hh]

theorem target_lemma : lemma_ore_every_perfect_number_is_harmonic_spec := by
  intro n hn hsum
  rw [hsum]
  suffices h : 2 ∣ n.divisors.card by
    simpa [Nat.mul_comm] using Nat.mul_dvd_mul_left n h
  by_contra h
  have hn0 : n ≠ 0 := by omega
  have he : 2 ∣ ∏ p ∈ n.primeFactors, ∑ k ∈ Finset.range (n.factorization p+1), p^k := by
    rw [← Nat.sum_divisors hn0, hsum]
    exact dvd_mul_right 2 n
  obtain ⟨p,hp,hpdiv⟩ := Nat.prime_two.prime.exists_mem_finset_dvd he
  have hodd : ¬ 2 ∣ n.factorization p + 1 := by
    intro hp'
    apply h
    rw [Nat.card_divisors hn0]
    exact dvd_trans hp' (Finset.dvd_prod_of_mem (fun p => n.factorization p + 1) hp)
  rw [Nat.dvd_iff_mod_eq_zero, geom_parity] at hpdiv
  by_cases hm : p % 2 = 0
  · simp [hm] at hpdiv
  · simp only [hm, ite_false] at hpdiv
    exact hodd (Nat.dvd_iff_mod_eq_zero.2 hpdiv)

#print axioms target_lemma

end CrowdSharp.Lemmas

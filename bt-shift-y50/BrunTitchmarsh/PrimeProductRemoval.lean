import BrunTitchmarsh.ConvolutionPrimeRemoval

/-! Restoring finitely many excluded primes in a convergent Euler product. -/
namespace BrunTitchmarsh
open Finset

theorem wheel_prime_product_restore {M : ℕ} (hM : M ≠ 0) {F : ℕ → ℝ} {a b : ℝ}
    (hpart : HasProd (fun p : Nat.Primes => if (p : ℕ).Coprime M then F p else 1) a)
    (hfull : HasProd (fun p : Nat.Primes => F p) b) :
    a * (∏ p ∈ M.primeFactors, F p) = b := by
  classical
  let s : Finset Nat.Primes := M.primeFactors.subtype Nat.Prime
  have hfin : HasProd (fun p : Nat.Primes => if p ∈ s then F p else 1)
      (∏ p ∈ M.primeFactors, F p) := by
    have h := hasProd_prod_of_ne_finset_one (L := SummationFilter.unconditional _) (s := s)
      (f := fun p : Nat.Primes => if p ∈ s then F p else 1)
      (fun p hp => if_neg hp)
    simp only [prod_ite_mem, inter_self] at h
    have heq : (∏ p ∈ s, F p) = ∏ p ∈ M.primeFactors, F p :=
      prod_subtype_of_mem F (fun p hp => Nat.prime_of_mem_primeFactors hp)
    rwa [heq] at h
  have h := hpart.mul hfin
  have heq : (fun p : Nat.Primes =>
      (if (p : ℕ).Coprime M then F p else 1) * (if p ∈ s then F p else 1)) =
        (fun p : Nat.Primes => F p) := by
    funext p
    have hs : p ∈ s ↔ ¬(p : ℕ).Coprime M := by
      have hsmem : p ∈ s ↔ (p : ℕ) ∈ M.primeFactors := Finset.mem_subtype
      rw [hsmem]
      simp only [Nat.mem_primeFactors, p.property, true_and, hM, and_true,
        p.property.coprime_iff_not_dvd, not_not]
      exact ⟨And.left, fun hp => ⟨hp, hM⟩⟩
    by_cases hc : (p : ℕ).Coprime M
    · rw [if_pos hc, if_neg (by simpa [hs] using hc), mul_one]
    · rw [if_neg hc, if_pos (hs.mpr hc), one_mul]
  change HasProd (fun p : Nat.Primes =>
    (if (p : ℕ).Coprime M then F p else 1) * (if p ∈ s then F p else 1)) _ at h
  rw [heq] at h
  exact h.unique hfull

end BrunTitchmarsh

import BrunTitchmarsh.ConvolutionSummability

/-! Finite removal of wheel primes from the signed convolution Euler product.
The nonzero modulus hypothesis is essential: every prime divides 0.
-/
namespace BrunTitchmarsh
open Finset

theorem convolution_signed_factor_pos {p : ℕ} (hp : p.Prime) :
    0 < 1 + 2 / ((p : ℝ) ^ 2 - 1) := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hden : (0 : ℝ) < (p : ℝ) ^ 2 - 1 := by nlinarith
  positivity

/-- Multiplying back the finitely many excluded prime factors gives the M=1 series. -/
theorem convolutionWeight_remove_primes {M : ℕ} (hM : M ≠ 0) :
    (∑' d : ℕ, convolutionWeight M d / d) *
      (∏ p ∈ M.primeFactors, (1 + 2 / ((p : ℝ) ^ 2 - 1))) =
        ∑' d : ℕ, convolutionWeight 1 d / d := by
  classical
  let s : Finset Nat.Primes := M.primeFactors.subtype Nat.Prime
  let F : ℕ → ℝ := fun p => 1 + 2 / ((p : ℝ) ^ 2 - 1)
  have hfin : HasProd (fun p : Nat.Primes => if p ∈ s then F p else 1)
      (∏ p ∈ M.primeFactors, F p) := by
    have h := hasProd_prod_of_ne_finset_one (L := SummationFilter.unconditional _) (s := s)
      (f := fun p : Nat.Primes => if p ∈ s then F p else 1)
      (fun p hp => if_neg hp)
    simp only [prod_ite_mem, inter_self] at h
    have heq : (∏ p ∈ s, F p) = ∏ p ∈ M.primeFactors, F p :=
      prod_subtype_of_mem F (fun p hp => Nat.prime_of_mem_primeFactors hp)
    rwa [heq] at h
  have h := (convolutionWeight_eulerProduct_unconditional M).mul hfin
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
  have h1 : HasProd (fun p : Nat.Primes => F p)
      (∑' d : ℕ, convolutionWeight 1 d / d) := by
    convert convolutionWeight_eulerProduct_unconditional 1 using 1
    funext p
    exact (if_pos (Nat.coprime_one_right (p : ℕ))).symm
  exact h.unique h1

theorem convolutionWeight_sum_eq_base_mul_factors {M : ℕ} (hM : M ≠ 0) :
    (∑' d : ℕ, convolutionWeight M d / d) =
      (∑' d : ℕ, convolutionWeight 1 d / d) *
        ∏ p ∈ M.primeFactors, (((p : ℝ) ^ 2 - 1) / ((p : ℝ) ^ 2 + 1)) := by
  have hprod : (∏ p ∈ M.primeFactors, (1 + 2 / ((p : ℝ) ^ 2 - 1))) ≠ 0 :=
    ne_of_gt (prod_pos (fun p hp => convolution_signed_factor_pos
      (Nat.prime_of_mem_primeFactors hp)))
  have h := (eq_div_iff hprod).mpr (convolutionWeight_remove_primes hM)
  rw [div_eq_mul_inv, ← prod_inv_distrib] at h
  rw [h]
  congr 1
  apply prod_congr rfl
  intro p hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt
  have hden : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have heq : 1 + 2 / ((p : ℝ) ^ 2 - 1) =
      ((p : ℝ) ^ 2 + 1) / ((p : ℝ) ^ 2 - 1) := by
    field_simp
    ring
  rw [heq, inv_div]

end BrunTitchmarsh

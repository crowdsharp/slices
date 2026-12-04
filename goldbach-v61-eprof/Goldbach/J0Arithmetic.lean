import Goldbach.ArithmeticCertificates
import Goldbach.RepairedJ

/-! Identification with the exact J0 divisor sum used by the regression
suite and the manuscript. Cutoffs here are natural numbers. -/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace ArithmeticSupports

theorem divisorSum_eq_interval {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (h : ℕ → ℝ) (N : ℕ) :
    divisorSum P h N = ∑ n ∈ Finset.Icc 1 N,
      if n ∣ primeProduct P then ∏ p ∈ n.primeFactors, h p else 0 := by
  have hf : (Finset.Icc 1 N).filter (fun n => n ∣ primeProduct P) =
      (primeProduct P).divisors.filter (fun n => n ≤ N) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_,hn⟩,hd⟩
      exact ⟨⟨hd,ne_of_gt (primeProduct_pos hP)⟩,hn⟩
    · rintro ⟨⟨hd,_⟩,hn⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd (primeProduct_pos hP),hn⟩,hd⟩
  rw [← Finset.sum_filter, hf, Finset.sum_filter]
  unfold divisorSum
  apply Finset.sum_congr rfl
  intro n hn
  have hc : (n : ℝ) ≤ (N : ℝ) ↔ n ≤ N := by exact_mod_cast (Iff.rfl : n ≤ N ↔ n ≤ N)
  by_cases hnN : n ≤ N
  · rw [if_pos (hc.mpr hnN), if_pos hnN]
  · rw [if_neg (fun h => hnN (hc.mp h)), if_neg hnN]

/-- Prime factors of an integer coprime to 6 are at least 5. -/
theorem primeFactors_ge_five {n p : ℕ} (hc : n.Coprime 6) (hp : p ∈ n.primeFactors) : 5 ≤ p := by
  have hprim := Nat.prime_of_mem_primeFactors hp
  have hdiv := Nat.dvd_of_mem_primeFactors hp
  by_contra hn
  have hp4 : p ≤ 4 := by omega
  interval_cases p <;> norm_num at hprim
  all_goals
    have hh := Nat.eq_one_of_dvd_coprimes hc hdiv (by decide)
    norm_num at hh

theorem dvd_rough_cutoff_iff {N n : ℕ} (hn : n ≤ N) :
    n ∣ primeProduct (roughPrimes (N+1)) ↔ Squarefree n ∧ n.Coprime 6 := by
  constructor
  · intro hd
    exact ⟨(primeProduct_squarefree (roughPrimes_prime (N+1))).squarefree_of_dvd hd,
      (roughPrimes_coprime_six (N+1)).of_dvd_left hd⟩
  · rintro ⟨hsq,hcop⟩
    apply (dvd_primeProduct_iff (roughPrimes_prime (N+1)) n).mpr
    refine ⟨hsq,?_⟩
    intro p hp
    apply mem_roughPrimes.mpr
    refine ⟨?_, primeFactors_ge_five hcop hp, Nat.prime_of_mem_primeFactors hp⟩
    have := Nat.le_of_mem_primeFactors hp
    omega

/-- Exact agreement with the rational definition already used to check small J0.
This closes the finite-support-to-arithmetic-to-regression-definition chain. -/
theorem J_eq_jFinite (N : ℕ) : J (roughPrimes (N+1)) N = (PaperAudit.jFinite N : ℝ) := by
  unfold J
  rw [divisorSum_eq_interval (roughPrimes_prime (N+1))]
  unfold PaperAudit.jFinite
  push_cast
  apply Finset.sum_congr rfl
  intro n hn
  have hc := dvd_rough_cutoff_iff (Finset.mem_Icc.mp hn).2
  by_cases hcond : Squarefree n ∧ n.Coprime 6
  · rw [if_pos (hc.mpr hcond), if_pos hcond]
    push_cast
    rfl
  · rw [if_neg (fun hd => hcond (hc.mp hd)), if_neg hcond]
    norm_num

end ArithmeticSupports
end Goldbach

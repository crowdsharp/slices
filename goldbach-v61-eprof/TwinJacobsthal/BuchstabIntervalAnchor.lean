import TwinJacobsthal.BuchstabNormalizedChain
import TwinJacobsthal.SelbergOptimizedBound

namespace TwinJacobsthal
open scoped BigOperators

/-- The refined budget controls actual two-class interval counts. -/
theorem buchstab_interval_lower {Q : Finset ℕ} (hprime : ∀ p ∈ Q, p.Prime)
    (A : ℕ → Finset ℕ) (hc : ∀ p ∈ Q, ∀ a ∈ A p, a < p)
    (hcard : ∀ p ∈ Q, (A p).card = 2) (L : ℕ)
    (lam : Finset ℕ → ℚ) (hl : SieveLower Q lam) :
    (L : ℚ) * sieveMain Q lam (fun p => 2 / (p : ℚ)) -
      nontrivialSieveRemainder Q lam (fun _ => 2) ≤
      (((Finset.range L).filter fun t => ∀ p ∈ Q, t % p ∉ A p).card : ℚ) := by
  have h := sieve_count_lower_nontrivial Q (intervalBadResidues L (fun _ => True) A)
    lam hl (fun p => 2 / (p : ℚ)) (fun _ => 2) (fun D hD => by
      rw [sieveInterval_true_card]
      exact selbergPrime_interval_discrepancy hprime A hc hcard L (Finset.mem_of_mem_erase hD))
  rw [sieveInterval_true_card, interval_survivors_card] at h
  simpa only [true_and] using h

theorem buchstab_interval_upper {Q : Finset ℕ} (hprime : ∀ p ∈ Q, p.Prime)
    (A : ℕ → Finset ℕ) (hc : ∀ p ∈ Q, ∀ a ∈ A p, a < p)
    (hcard : ∀ p ∈ Q, (A p).card = 2) (L : ℕ)
    (lam : Finset ℕ → ℚ) (hu : SieveUpper Q lam) :
    (((Finset.range L).filter fun t => ∀ p ∈ Q, t % p ∉ A p).card : ℚ) ≤
      (L : ℚ) * sieveMain Q lam (fun p => 2 / (p : ℚ)) +
      nontrivialSieveRemainder Q lam (fun _ => 2) := by
  have h := sieve_count_upper_nontrivial Q (intervalBadResidues L (fun _ => True) A)
    lam hu (fun p => 2 / (p : ℚ)) (fun _ => 2) (fun D hD => by
      rw [sieveInterval_true_card]
      exact selbergPrime_interval_discrepancy hprime A hc hcard L (Finset.mem_of_mem_erase hD))
  rw [sieveInterval_true_card, interval_survivors_card] at h
  simpa only [true_and] using h

def buchstabSinglePrime (p : ℕ) : Finset ℕ → ℚ :=
  buchstabStep p (fun _ => 1) (fun _ => 1)

theorem buchstabSinglePrime_lower (p : ℕ) : SieveLower {p} (buchstabSinglePrime p) := by
  exact buchstabStep_lower ∅ p (by simp) _ _
    (BuchstabWeight.empty false).lower (BuchstabWeight.empty true).upper

theorem buchstabSinglePrime_upper (p : ℕ) : SieveUpper {p} (buchstabSinglePrime p) := by
  exact buchstabStep_upper ∅ p (by simp) _ _
    (BuchstabWeight.empty true).upper (BuchstabWeight.empty false).lower

theorem buchstabSinglePrime_remainder (p : ℕ) :
    sieveRemainder {p} (buchstabSinglePrime p) (fun _ => 2) = 3 := by
  rw [← Finset.insert_empty (a := p), buchstabSinglePrime, sieveRemainder_buchstabStep ∅ p (by simp)]
  norm_num [sieveRemainder_empty]

theorem buchstabSinglePrime_nontrivialRemainder (p : ℕ) :
    nontrivialSieveRemainder {p} (buchstabSinglePrime p) (fun _ => 2) = 2 := by
  rw [← Finset.insert_empty (a := p), buchstabSinglePrime, nontrivialSieveRemainder_buchstabStep ∅ p (by simp)]
  norm_num [nontrivialSieveRemainder_empty, sieveRemainder_empty]

theorem buchstabSinglePrime_main (p : ℕ) :
    sieveMain {p} (buchstabSinglePrime p) (fun q => 2 / (q : ℚ)) = 1 - 2 / (p : ℚ) := by
  rw [← Finset.insert_empty (a := p), buchstabSinglePrime, sieveMain_buchstabStep ∅ p (by simp)]
  simp [sieveMain]

theorem buchstab_single_prime_interval_error {p : ℕ} (hp : p.Prime)
    (A : ℕ → Finset ℕ) (hc : ∀ a ∈ A p, a < p) (hcard : (A p).card = 2) (L : ℕ) :
    |(((Finset.range L).filter fun t => t % p ∉ A p).card : ℚ) -
      (L : ℚ) * (1 - 2 / (p : ℚ))| ≤ 2 := by
  have hprime : ∀ q ∈ ({p} : Finset ℕ), q.Prime := by simpa using hp
  have hc' : ∀ q ∈ ({p} : Finset ℕ), ∀ a ∈ A q, a < q := by simpa using hc
  have hcard' : ∀ q ∈ ({p} : Finset ℕ), (A q).card = 2 := by simpa using hcard
  have hl := buchstab_interval_lower hprime A hc' hcard' L _ (buchstabSinglePrime_lower p)
  have hu := buchstab_interval_upper hprime A hc' hcard' L _ (buchstabSinglePrime_upper p)
  simp only [buchstabSinglePrime_main, buchstabSinglePrime_nontrivialRemainder,
    Finset.mem_singleton, forall_eq] at hl hu
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem buchstab_prime_five_interval_error (A : ℕ → Finset ℕ)
    (hc : ∀ a ∈ A 5, a < 5) (hcard : (A 5).card = 2) (L : ℕ) :
    |(((Finset.range L).filter fun t => t % 5 ∉ A 5).card : ℚ) -
      (L : ℚ) * (3 / 5)| ≤ 2 := by
  convert buchstab_single_prime_interval_error (by decide : Nat.Prime 5) A hc hcard L using 1
  norm_num

theorem buchstab_empty_anchor_normalized (s z : ℝ) (a : Finset ℕ → ℚ) :
    buchstabNormalizedError s z (nontrivialSieveRemainder ∅ a (fun _ => 2) : ℝ) = 0 := by
  simp [nontrivialSieveRemainder_empty, buchstabNormalizedError]

theorem buchstab_prime_five_normalized (s z : ℝ) :
    buchstabNormalizedError s z
      (nontrivialSieveRemainder {5} (buchstabSinglePrime 5) (fun _ => 2) : ℝ) =
      2 * (Real.log z)^2 * z^(-s) := by
  rw [buchstabSinglePrime_nontrivialRemainder]
  norm_num [buchstabNormalizedError]
  ring

/-- Starting from the empty support isolates exactly the first-prime budget 2.
Later subbranches still use the full remainder. -/
theorem buchstabChain_five_normalized (ps : List ℕ) (hf : BuchstabFresh ∅ (5 :: ps))
    (b : ℕ → Finset ℕ → ℚ) (h₅ : b 5 ∅ = 1) (s : ℝ) {z : ℝ} (hz : 1 < z)
    (hp : ∀ t ∈ buchstabStages ∅ (5 :: ps), 1 < (t.1 : ℝ)) :
    buchstabNormalizedError s z
      (nontrivialSieveRemainder (buchstabChainSupport ∅ (5 :: ps))
        (buchstabChain (5 :: ps) (fun _ => 1) b) (fun _ => 2) : ℝ) =
      2 * (Real.log z)^2 * z^(-s) +
      ((buchstabStages {5} ps).map (fun t => (2 / (t.1 : ℝ)) *
        (Real.log z / Real.log (t.1 : ℝ))^2 * buchstabNormalizedError
          (s * Real.log z / Real.log (t.1 : ℝ) - 1) (t.1 : ℝ)
          (sieveRemainder t.2 (b t.1) (fun _ => 2) : ℝ))).sum := by
  have h := nontrivialSieveRemainder_buchstabChain_normalized ∅ (5 :: ps) hf
    (fun _ => 1) b s hz (by norm_num : (1 : ℝ) < 5) hp
  rw [buchstab_empty_anchor_normalized] at h
  simp only [mul_zero, zero_add, buchstabStages, List.map_cons, List.sum_cons,
    Finset.insert_empty, sieveRemainder_empty, h₅, abs_one, Rat.cast_one, Nat.cast_ofNat] at h
  rw [← buchstabNormalizedError_subterm s 1 hz (by norm_num : (1 : ℝ) < 5)] at h
  norm_num only [mul_one] at h
  convert h using 1
  unfold buchstabNormalizedError
  ring

end TwinJacobsthal

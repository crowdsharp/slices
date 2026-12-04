import TwinJacobsthal.BuchstabCandidate
import TwinJacobsthal.ShiftedPrimeSieve

open scoped BigOperators
namespace TwinJacobsthal

/-- The empty intersection has zero counting error even when local forbidden
classes collide. The remainder therefore omits its empty term. -/
theorem interval_lower_nontrivial_at_most_two (Q : Finset ℕ) (A : ℕ → Finset ℕ)
    (lam : Finset ℕ → ℚ) (hl : SieveLower Q lam)
    (hp : ∀ p ∈ Q, p.Prime) (hc : ∀ p ∈ Q, ∀ a ∈ A p, a < p)
    (hcard : ∀ p ∈ Q, (A p).card ≤ 2) (L : ℕ) :
    (L : ℚ) * sieveMain Q lam (fun p => ((A p).card : ℚ) / p) -
      nontrivialSieveRemainder Q lam (fun _ => 2) ≤
      (((Finset.range L).filter fun t => ∀ p ∈ Q, t % p ∉ A p).card : ℚ) := by
  have hcop : Set.Pairwise (Q : Set ℕ) Nat.Coprime := by
    intro p hpp q hqq hne
    exact (Nat.coprime_primes (hp p hpp) (hp q hqq)).mpr hne
  have he (D : Finset ℕ) (hD : D ∈ Q.powerset.erase ∅) :
      |(((D.inf (intervalBadResidues L (fun _ => True) A)).card) : ℚ) -
        (L : ℚ) * ∏ p ∈ D, ((A p).card : ℚ) / p| ≤ ∏ _p ∈ D, (2 : ℚ) := by
    have hd := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hD)
    rw [interval_inf_card]
    simp only [true_and]
    apply (crt_intersection_discrepancy_le D A (fun p hpp => (hp p (hd hpp)).pos)
      (hcop.mono (Finset.coe_subset.mpr hd)) (fun p hpp => hc p (hd hpp)) L).trans
    apply Finset.prod_le_prod
    · intro p _; positivity
    · intro p hpp; exact_mod_cast hcard p (hd hpp)
  have h := sieve_count_lower_nontrivial Q (intervalBadResidues L (fun _ => True) A)
    lam hl (fun p => ((A p).card : ℚ) / p) (fun _ => 2) (by
      intro D hD
      rw [sieveInterval_true_card]
      exact he D hD)
  rw [sieveInterval_true_card, interval_survivors_card] at h
  simpa only [true_and] using h

/-- A certified two-class main term remains a valid lower enclosure when
classes collide. The same candidate supplies its weights and refined error.
The zero fallback and nonpositive candidates need no normalization claim. -/
theorem BuchstabCandidate.interval_lower_at_most_two {Q : Finset ℕ}
    (c : BuchstabCandidate false Q) (hp : ∀ p ∈ Q, p.Prime)
    (h3 : ∀ p ∈ Q, 3 ≤ p) (A : ℕ → Finset ℕ)
    (hc : ∀ p ∈ Q, ∀ a ∈ A p, a < p) (hcard : ∀ p ∈ Q, (A p).card ≤ 2) (L : ℕ) :
    (L : ℚ) * c.main - c.rootError ≤
      (((Finset.range L).filter fun t => ∀ p ∈ Q, t % p ∉ A p).card : ℚ) := by
  have hL : (0 : ℚ) ≤ L := Nat.cast_nonneg L
  by_cases hm : 0 < c.main
  · have hl := (c.normalized_of_main_pos hm).lower
    have hm0 : 0 ≤ sieveMain Q c.weights (fun p => 2 / (p : ℚ)) :=
      hm.le.trans c.main_bound
    have htrans := sieveMain_transfer Q c.weights (fun p => 2 / (p : ℚ))
      (fun p => ((A p).card : ℚ) / p) hl
      (fun p _ => by positivity)
      (by
        intro p hpp
        apply div_le_div_of_nonneg_right (by exact_mod_cast hcard p hpp)
        exact Nat.cast_nonneg p)
      (by
        intro p hpp
        have hpq : (0 : ℚ) < p := by exact_mod_cast (hp p hpp).pos
        apply (div_lt_iff₀ hpq).mpr
        have h3q : (3 : ℚ) ≤ p := by exact_mod_cast h3 p hpp
        linarith) hm0
    have hfinite := interval_lower_nontrivial_at_most_two Q A c.weights hl hp hc hcard L
    have hmain := mul_le_mul_of_nonneg_left (c.main_bound.trans htrans) hL
    have herr := c.nontrivial_remainder_le
    linarith
  · have hmain : (L : ℚ) * c.main ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hL (le_of_not_gt hm)
    have hc0 : (0 : ℚ) ≤
        ((Finset.range L).filter fun t => ∀ p ∈ Q, t % p ∉ A p).card := Nat.cast_nonneg _
    linarith [c.rootError_nonneg]

end TwinJacobsthal

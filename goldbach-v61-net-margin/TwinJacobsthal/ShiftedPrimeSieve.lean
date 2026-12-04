import TwinJacobsthal.WeightedSieveBounds

namespace TwinJacobsthal
open scoped BigOperators

/-- CRT discrepancy including the zero-class case; the empty support has
zero actual error. Positivity of the number of classes is not assumed. -/
theorem crt_intersection_discrepancy_le (Q : Finset ℕ) (A : ℕ → Finset ℕ)
    (hpos : ∀ p ∈ Q, 0 < p) (hcop : Set.Pairwise (Q : Set ℕ) Nat.Coprime)
    (hc : ∀ p ∈ Q, ∀ a ∈ A p, a < p) (L : ℕ) :
    |(((Finset.range L).filter fun t => ∀ p ∈ Q, t % p ∈ A p).card : ℚ) -
      (L : ℚ) * ∏ p ∈ Q, ((A p).card : ℚ) / p| ≤ ∏ p ∈ Q, ((A p).card : ℚ) := by
  classical
  by_cases hn : ∀ p ∈ Q, (A p).Nonempty
  · exact le_of_lt (crt_intersection_discrepancy Q A hpos hcop hc hn L)
  · push_neg at hn
    obtain ⟨p, hp, he⟩ := hn
    have hem : A p = ∅ := Finset.not_nonempty_iff_eq_empty.mp he
    have hx : (Finset.range L).filter (fun t => ∀ q ∈ Q, t % q ∈ A q) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro t _ h
      simpa [hem] using h p hp
    have hw : (∏ q ∈ Q, ((A q).card : ℚ)) = 0 :=
      Finset.prod_eq_zero hp (by simp [hem])
    have hg : (∏ q ∈ Q, ((A q).card : ℚ) / q) = 0 :=
      Finset.prod_eq_zero hp (by simp [hem])
    simp [hx, hw, hg]

/-- A genuine interval lower sieve, with the universal two-class remainder. -/
theorem interval_weighted_sieve_lower (Q : Finset ℕ) (A : ℕ → Finset ℕ)
    (lam : Finset ℕ → ℚ) (hl : SieveLower Q lam)
    (hpos : ∀ p ∈ Q, 0 < p) (hcop : Set.Pairwise (Q : Set ℕ) Nat.Coprime)
    (hc : ∀ p ∈ Q, ∀ a ∈ A p, a < p) (hcard : ∀ p ∈ Q, (A p).card ≤ 2) (L : ℕ) :
    (L : ℚ) * sieveMain Q lam (fun p => ((A p).card : ℚ) / p) -
      sieveRemainder Q lam (fun _ => 2) ≤
      (((Finset.range L).filter fun t => ∀ p ∈ Q, t % p ∉ A p).card : ℚ) := by
  have he (D : Finset ℕ) (hD : D ∈ Q.powerset) :
      |(((D.inf (intervalBadResidues L (fun _ => True) A)).card) : ℚ) -
        (L : ℚ) * ∏ p ∈ D, ((A p).card : ℚ) / p| ≤ ∏ _p ∈ D, (2 : ℚ) := by
    have hd := Finset.mem_powerset.mp hD
    rw [interval_inf_card]
    simp only [true_and]
    apply (crt_intersection_discrepancy_le D A (fun p hp => hpos p (hd hp))
      (hcop.mono (Finset.coe_subset.mpr hd)) (fun p hp => hc p (hd hp)) L).trans
    apply Finset.prod_le_prod
    · intro p _; positivity
    · intro p hp; exact_mod_cast hcard p (hd hp)
  have h := sieve_count_lower_main Q (intervalBadResidues L (fun _ => True) A)
    lam hl L (fun p => ((A p).card : ℚ) / p) (fun _ => 2) he
  rw [interval_survivors_card] at h
  simpa only [true_and] using h

/-- The universal error sum is exactly the paper's sum |lambda_U| 2^|U|. -/
theorem sieveRemainder_two (Q : Finset ℕ) (lam : Finset ℕ → ℚ) :
    sieveRemainder Q lam (fun _ => 2) = ∑ U ∈ Q.powerset, |lam U| * 2^U.card := by
  simp [sieveRemainder]

/-- The full shifted-prime interval transfer. `base p` is the corresponding
reference prime, with coefficients transported by the same subset labels.
No positivity or independence of the actual forbidden sets is assumed. -/
theorem interval_shifted_prime_sieve (Q : Finset ℕ) (base : ℕ → ℕ)
    (A : ℕ → Finset ℕ) (lam : Finset ℕ → ℚ) (hl : SieveLower Q lam)
    (hq : ∀ p ∈ Q, p.Prime) (hb : ∀ p ∈ Q, 3 ≤ base p)
    (hshift : ∀ p ∈ Q, base p ≤ p)
    (hc : ∀ p ∈ Q, ∀ a ∈ A p, a < p) (hcard : ∀ p ∈ Q, (A p).card ≤ 2)
    (L : ℕ) (R : ℚ) (hR : sieveRemainder Q lam (fun _ => 2) ≤ R)
    (hm : 0 ≤ sieveMain Q lam (fun p => 2 / (base p : ℚ))) :
    (L : ℚ) * (sieveDensity Q (fun p => ((A p).card : ℚ) / p) /
      sieveDensity Q (fun p => 2 / (base p : ℚ))) *
      sieveMain Q lam (fun p => 2 / (base p : ℚ)) - R ≤
      (((Finset.range L).filter fun t => ∀ p ∈ Q, t % p ∉ A p).card : ℚ) ∧
    (L : ℚ) * sieveMain Q lam (fun p => 2 / (base p : ℚ)) - R ≤
      (((Finset.range L).filter fun t => ∀ p ∈ Q, t % p ∉ A p).card : ℚ) := by
  let old : ℕ → ℚ := fun p => 2 / (base p : ℚ)
  let new : ℕ → ℚ := fun p => ((A p).card : ℚ) / p
  have hp : ∀ p ∈ Q, 0 < p := fun p h => (hq p h).pos
  have hcop : Set.Pairwise (Q : Set ℕ) Nat.Coprime := by
    intro p hp q hq' hne
    exact (Nat.coprime_primes (hq p hp) (hq q hq')).mpr hne
  have hn : ∀ p ∈ Q, 0 ≤ new p := fun p _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hle : ∀ p ∈ Q, new p ≤ old p := by
    intro p h
    exact (shifted_density_le (by exact_mod_cast (show 0 < base p by have := hb p h; omega))
      (by exact_mod_cast hshift p h) (Nat.cast_nonneg (A p).card)
      (by exact_mod_cast hcard p h)).2
  have ho : ∀ p ∈ Q, old p < 1 := by
    intro p h
    dsimp [old]
    have hbase : (3 : ℚ) ≤ base p := by exact_mod_cast hb p h
    apply (div_lt_iff₀ (by linarith : (0 : ℚ) < base p)).mpr
    linarith
  have hmain := sieveMain_scaled_transfer Q lam old new hl hn hle ho
  have hmain' := sieveMain_transfer Q lam old new hl hn hle ho hm
  have hcount := interval_weighted_sieve_lower Q A lam hl hp hcop hc hcard L
  have hL : (0 : ℚ) ≤ L := Nat.cast_nonneg L
  have hscaled := mul_le_mul_of_nonneg_left hmain hL
  have hplain := mul_le_mul_of_nonneg_left hmain' hL
  change (L : ℚ) * (sieveDensity Q new / sieveDensity Q old) * sieveMain Q lam old - R ≤ _ ∧
    (L : ℚ) * sieveMain Q lam old - R ≤ _
  constructor <;> nlinarith

/-- Lemma 3.3 applied to weights actually built by finite Buchstab recursion. -/
theorem buchstab_shifted_prime_sieve (Q : Finset ℕ) (base : ℕ → ℕ)
    (A : ℕ → Finset ℕ) (lam : Finset ℕ → ℚ) (hbuild : BuchstabWeight false Q lam)
    (hq : ∀ p ∈ Q, p.Prime) (hb : ∀ p ∈ Q, 3 ≤ base p)
    (hshift : ∀ p ∈ Q, base p ≤ p)
    (hc : ∀ p ∈ Q, ∀ a ∈ A p, a < p) (hcard : ∀ p ∈ Q, (A p).card ≤ 2)
    (L : ℕ) (R : ℚ) (hR : sieveRemainder Q lam (fun _ => 2) ≤ R)
    (hm : 0 ≤ sieveMain Q lam (fun p => 2 / (base p : ℚ))) :
    (L : ℚ) * (sieveDensity Q (fun p => ((A p).card : ℚ) / p) /
      sieveDensity Q (fun p => 2 / (base p : ℚ))) *
      sieveMain Q lam (fun p => 2 / (base p : ℚ)) - R ≤
      (((Finset.range L).filter fun t => ∀ p ∈ Q, t % p ∉ A p).card : ℚ) ∧
    (L : ℚ) * sieveMain Q lam (fun p => 2 / (base p : ℚ)) - R ≤
      (((Finset.range L).filter fun t => ∀ p ∈ Q, t % p ∉ A p).card : ℚ) :=
  interval_shifted_prime_sieve Q base A lam hbuild.lower hq hb hshift hc hcard L R hR hm

end TwinJacobsthal

import TwinJacobsthal.SelbergOptimality
import TwinJacobsthal.ShiftedPrimeSieve

namespace TwinJacobsthal
open scoped BigOperators
noncomputable section

/-- The Selberg main-term identity stated using the existing real G2 function. -/
theorem selbergPrimeSquare_main_G2 {x : ℝ} (hx : 1<x) :
    (sieveMain (contourPrimeSupport x)
      (selbergSquare (contourPrimeSupport x) (selbergPrimeWeight (contourPrimeSupport x) x))
      (fun p => 2/(p:ℚ)):ℝ)=1/G2 x := by
  rw [selbergPrimeSquare_main (fun _ hp => (mem_contourPrimeSupport.mp hp).2.1) hx]
  simp only [Rat.cast_div, Rat.cast_one, selbergG2_cast_contour]

/-- The double remainder really runs only over divisors below the cutoff. -/
theorem selbergPrimeSquare_remainder_cutoff (Q : Finset ℕ) (x : ℝ) :
    sieveRemainder Q (selbergSquare Q (selbergPrimeWeight Q x)) (fun _ => 2)≤
      ∑ d ∈ selbergDivisorFamily Q x, ∑ e ∈ selbergDivisorFamily Q x,
        |selbergPrimeWeight Q x d*selbergPrimeWeight Q x e| * (2:ℚ)^(d ∪ e).card := by
  apply (selbergSquare_remainder_le_double Q (selbergPrimeWeight Q x)).trans_eq
  symm
  calc
    _ = ∑ d ∈ selbergDivisorFamily Q x, ∑ e ∈ Q.powerset,
        |selbergPrimeWeight Q x d*selbergPrimeWeight Q x e| * (2:ℚ)^(d ∪ e).card := by
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_subset (selbergDivisorFamily_subset Q x)
      intro e _ he
      simp only [selbergPrimeWeight_zero he, mul_zero, abs_zero, zero_mul]
    _ = _ := by
      apply Finset.sum_subset (selbergDivisorFamily_subset Q x)
      intro d _ hd
      simp only [selbergPrimeWeight_zero hd, zero_mul, abs_zero, Finset.sum_const_zero]

/-- The literal lcm version of the first remainder inequality in Lemma 3.1(1). -/
theorem selbergPrimeSquare_remainder_lcm {Q : Finset ℕ}
    (hprime : ∀ p ∈ Q, p.Prime) (x : ℝ) :
    sieveRemainder Q (selbergSquare Q (selbergPrimeWeight Q x)) (fun _ => 2)≤
      ∑ d ∈ selbergDivisorFamily Q x, ∑ e ∈ selbergDivisorFamily Q x,
        |selbergPrimeWeight Q x d*selbergPrimeWeight Q x e| *
          (2:ℚ)^(Nat.lcm (∏ p ∈ d, p) (∏ p ∈ e, p)).primeFactors.card := by
  apply (selbergPrimeSquare_remainder_cutoff Q x).trans_eq
  apply Finset.sum_congr rfl
  intro d hd
  apply Finset.sum_congr rfl
  intro e he
  rw [selbergLCM_omega hprime hd he]

/-- The optimized finite upper sieve, retaining the exact aggregated remainder. -/
theorem selbergPrime_survivor_bound_remainder {α : Type*} [Fintype α] [DecidableEq α]
    {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 5≤p) {x : ℝ} (hx : 1<x)
    (bad : ℕ → Finset α) (L : ℚ)
    (he : ∀ D ∈ Q.powerset,
      |((D.inf bad).card:ℚ)-L*(∏ p ∈ D, 2/(p:ℚ))| ≤ ∏ _p ∈ D, (2:ℚ)) :
    ((sieveSurvivors Finset.univ Q bad).card:ℚ)≤L/selbergG2 Q x+
      sieveRemainder Q (selbergSquare Q (selbergPrimeWeight Q x)) (fun _ => 2) := by
  have h := sieve_count_upper_main Q bad (selbergSquare Q (selbergPrimeWeight Q x))
    (selbergPrimeWeight_upper hQ hx) L (fun p => 2/(p:ℚ)) (fun _ => 2) he
  rw [selbergPrimeSquare_main hQ hx] at h
  simpa only [mul_one_div] using h

/-- Full optimized finite survivor bound, with both main term and remainder evaluated. -/
theorem selbergPrime_survivor_bound {α : Type*} [Fintype α] [DecidableEq α]
    {Q : Finset ℕ} (hQ : ∀ p ∈ Q, 5≤p) {x : ℝ} (hx : 1<x)
    (bad : ℕ → Finset α) (L : ℚ)
    (he : ∀ D ∈ Q.powerset,
      |((D.inf bad).card:ℚ)-L*(∏ p ∈ D, 2/(p:ℚ))| ≤ ∏ _p ∈ D, (2:ℚ)) :
    ((sieveSurvivors Finset.univ Q bad).card:ℚ)≤
      L/selbergG2 Q x+(selbergQ6 Q x/selbergG2 Q x)^2 := by
  exact (selbergPrime_survivor_bound_remainder hQ hx bad L he).trans
    (add_le_add_left (selbergPrimeSquare_remainder hQ hx) _)

/-- Actual two-class intervals satisfy all intersection hypotheses by CRT. -/
theorem selbergPrime_interval_discrepancy {Q : Finset ℕ}
    (hprime : ∀ p ∈ Q, p.Prime) (A : ℕ → Finset ℕ)
    (hc : ∀ p ∈ Q, ∀ a ∈ A p, a<p) (hcard : ∀ p ∈ Q, (A p).card=2)
    (L : ℕ) {D : Finset ℕ} (hD : D ∈ Q.powerset) :
    |((D.inf (intervalBadResidues L (fun _ => True) A)).card:ℚ)-
      (L:ℚ)*(∏ p ∈ D, 2/(p:ℚ))| ≤ ∏ _p ∈ D, (2:ℚ) := by
  have hd := Finset.mem_powerset.mp hD
  have hcop : Set.Pairwise (D : Set ℕ) Nat.Coprime := by
    intro p hp q hq hpq
    exact (Nat.coprime_primes (hprime p (hd hp)) (hprime q (hd hq))).mpr hpq
  have h := crt_intersection_discrepancy_le D A
    (fun p hp => (hprime p (hd hp)).pos) hcop (fun p hp => hc p (hd hp)) L
  have hcD : ∀ p ∈ D, ((A p).card:ℚ)=2 := by
    intro p hp
    rw [hcard p (hd hp)]
    norm_num
  rw [interval_inf_card]
  simp only [true_and]
  have hg : (∏ p ∈ D, ((A p).card:ℚ)/(p:ℚ))=∏ p ∈ D, 2/(p:ℚ) :=
    Finset.prod_congr rfl (fun p hp => by rw [hcD p hp])
  rw [hg, Finset.prod_congr rfl hcD] at h
  exact h

/-- Interval form of the optimized bound, with its actual aggregated error term. -/
theorem selbergPrime_interval_bound_remainder {Q : Finset ℕ}
    (hprime : ∀ p ∈ Q, p.Prime) (hQ : ∀ p ∈ Q, 5≤p)
    {x : ℝ} (hx : 1<x) (A : ℕ → Finset ℕ)
    (hc : ∀ p ∈ Q, ∀ a ∈ A p, a<p) (hcard : ∀ p ∈ Q, (A p).card=2) (L : ℕ) :
    (((Finset.range L).filter fun t => ∀ p ∈ Q, t % p ∉ A p).card:ℚ)≤
      (L:ℚ)/selbergG2 Q x+
        sieveRemainder Q (selbergSquare Q (selbergPrimeWeight Q x)) (fun _ => 2) := by
  have h := selbergPrime_survivor_bound_remainder hQ hx
    (intervalBadResidues L (fun _ => True) A) (L:ℚ)
    (fun _ hd => selbergPrime_interval_discrepancy hprime A hc hcard L hd)
  rw [interval_survivors_card] at h
  simpa only [true_and] using h

/-- Selberg's two-residue upper bound for every interval and every finite prime support. -/
theorem selbergPrime_interval_bound {Q : Finset ℕ}
    (hprime : ∀ p ∈ Q, p.Prime) (hQ : ∀ p ∈ Q, 5≤p)
    {x : ℝ} (hx : 1<x) (A : ℕ → Finset ℕ)
    (hc : ∀ p ∈ Q, ∀ a ∈ A p, a<p) (hcard : ∀ p ∈ Q, (A p).card=2) (L : ℕ) :
    (((Finset.range L).filter fun t => ∀ p ∈ Q, t % p ∉ A p).card:ℚ)≤
      (L:ℚ)/selbergG2 Q x+(selbergQ6 Q x/selbergG2 Q x)^2 := by
  exact (selbergPrime_interval_bound_remainder hprime hQ hx A hc hcard L).trans
    (add_le_add_left (selbergPrimeSquare_remainder hQ hx) _)

/-- Lemma 3.1(1)'s full interval inequality, with independent real sieve and divisor cutoffs. -/
theorem contourSelberg_interval_bound (z : ℝ) {x : ℝ} (hx : 1<x)
    (A : ℕ → Finset ℕ)
    (hc : ∀ p ∈ contourPrimeSupport z, ∀ a ∈ A p, a<p)
    (hcard : ∀ p ∈ contourPrimeSupport z, (A p).card=2) (L : ℕ) :
    (((Finset.range L).filter fun t => ∀ p ∈ contourPrimeSupport z, t % p ∉ A p).card:ℝ)≤
      (L:ℝ)/(selbergG2 (contourPrimeSupport z) x:ℝ)+
        ((selbergQ6 (contourPrimeSupport z) x:ℝ)/(selbergG2 (contourPrimeSupport z) x:ℝ))^2 := by
  exact_mod_cast selbergPrime_interval_bound
    (fun _ hp => (mem_contourPrimeSupport.mp hp).1)
    (fun _ hp => (mem_contourPrimeSupport.mp hp).2.1) hx A hc hcard L

/-- Unrestricted-support specialization in the real Q6 and G2 used by the analytic development. -/
theorem contourSelberg_interval_bound_Q6_G2 {x : ℝ} (hx : 1<x)
    (A : ℕ → Finset ℕ)
    (hc : ∀ p ∈ contourPrimeSupport x, ∀ a ∈ A p, a<p)
    (hcard : ∀ p ∈ contourPrimeSupport x, (A p).card=2) (L : ℕ) :
    (((Finset.range L).filter fun t => ∀ p ∈ contourPrimeSupport x, t % p ∉ A p).card:ℝ)≤
      (L:ℝ)/G2 x+(Q6 x/G2 x)^2 := by
  simpa only [selbergQ6_cast_contour, selbergG2_cast_contour] using
    contourSelberg_interval_bound x hx A hc hcard L

end
end TwinJacobsthal

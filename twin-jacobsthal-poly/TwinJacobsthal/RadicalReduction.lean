import TwinJacobsthal.GeneralPairedReduction

namespace TwinJacobsthal

/-- Product of the distinct prime divisors; the lemmas below specify the positive domain. -/
noncomputable def primeRadical (n : ℕ) : ℕ := n.primeFactors.toList.prod

theorem primeRadical_support (n : ℕ) : PrimeSupport n.primeFactors.toList := by
  refine ⟨Finset.nodup_toList _, ?_⟩
  intro p hp
  exact Nat.prime_of_mem_primeFactors (Finset.mem_toList.mp hp)

theorem primeRadical_squarefree (n : ℕ) : Squarefree (primeRadical n) :=
  (primeRadical_support n).squarefree

theorem primeRadical_primeFactors (n : ℕ) : (primeRadical n).primeFactors = n.primeFactors := by
  simpa only [primeRadical, Finset.toList_toFinset] using (primeRadical_support n).primeFactors

theorem coprime_primeRadical_iff {n : ℕ} (hn : n ≠ 0) (x : ℕ) :
    Nat.Coprime x (primeRadical n) ↔ Nat.Coprime x n := by
  rw [primeRadical, Nat.coprime_list_prod_right_iff]
  constructor
  · intro h
    apply Nat.coprime_of_dvd
    intro p hp hpx hpn
    have hmem := (Nat.mem_primeFactors_of_ne_zero hn).mpr ⟨hp, hpn⟩
    have hc := h p (Finset.mem_toList.mpr hmem)
    exact (hp.coprime_iff_not_dvd.mp hc.symm) hpx
  · intro h p hp
    exact Nat.Coprime.of_dvd_right
      ((Nat.mem_primeFactors_of_ne_zero hn).mp (Finset.mem_toList.mp hp)).2 h

theorem int_gcd_primeRadical_iff {n : ℕ} (hn : n ≠ 0) (x : ℤ) :
    Int.gcd x (primeRadical n) = 1 ↔ Int.gcd x n = 1 := by
  change Nat.Coprime x.natAbs (primeRadical n) ↔ Nat.Coprime x.natAbs n
  exact coprime_primeRadical_iff hn _

theorem pairGood_primeRadical_iff {n : ℕ} (hn : n ≠ 0) (a b : ℤ) :
    PairGood (primeRadical n) a b ↔ PairGood n a b := by
  simp only [PairGood, int_gcd_primeRadical_iff hn]

theorem pairedBound_primeRadical_iff {n L : ℕ} (hn : n ≠ 0) :
    PairedBound (primeRadical n) L ↔ PairedBound n L := by
  simp only [PairedBound, pairGood_primeRadical_iff hn]

theorem exists_pairedBound_of_ne_zero {n : ℕ} (hn : n ≠ 0) : ∃ L, PairedBound n L := by
  obtain ⟨L, hL⟩ := exists_pairedBound_of_squarefree (primeRadical_squarefree n)
  exact ⟨L, (pairedBound_primeRadical_iff hn).mp hL⟩

theorem pairedJacobsthal_exact_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    PairedExact n (pairedJacobsthal n) := by
  classical
  have he := exists_pairedBound_of_ne_zero hn
  unfold pairedJacobsthal
  rw [dif_pos he]
  exact ⟨Nat.find_spec he, fun _ hL => Nat.find_min' he hL⟩

theorem pairedJacobsthal_primeRadical {n : ℕ} (hn : n ≠ 0) :
    pairedJacobsthal (primeRadical n) = pairedJacobsthal n := by
  have hr := pairedJacobsthal_exact (primeRadical_squarefree n)
  have he : PairedExact n (pairedJacobsthal (primeRadical n)) :=
    ⟨(pairedBound_primeRadical_iff hn).mp hr.1,
      fun L hL => hr.2 L ((pairedBound_primeRadical_iff hn).mpr hL)⟩
  exact pairedExact_unique he (pairedJacobsthal_exact_of_ne_zero hn)

/-- The squarefree-domain maximum also bounds every positive modulus with the same omega. -/
theorem GeneralPairedExact.bound_all_positive {k J n : ℕ} (h : GeneralPairedExact k J)
    (hn : n ≠ 0) (hk : n.primeFactors.card = k) : pairedJacobsthal n ≤ J := by
  rw [← pairedJacobsthal_primeRadical hn]
  exact h.1 _ (primeRadical_squarefree n) (by rw [primeRadical_primeFactors]; exact hk)

end TwinJacobsthal

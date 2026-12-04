import TwinJacobsthal.AttainedRows85

namespace TwinJacobsthal

/-- The attained covering maximum for k distinct primes all at least five. -/
noncomputable def fivePrimeCoverMaximum (k : ℕ) : ℕ :=
  Classical.choose (exists_coverExactAtLeastFive k)

theorem fivePrimeCoverMaximum_exact (k : ℕ) :
    CoverExactAtLeastFive k (fivePrimeCoverMaximum k) :=
  Classical.choose_spec (exists_coverExactAtLeastFive k)

theorem CoverExactAtLeastFive.eq_maximum {k c : ℕ} (h : CoverExactAtLeastFive k c) :
    c = fivePrimeCoverMaximum k := by
  have hmax := fivePrimeCoverMaximum_exact k
  obtain ⟨ps,hp,hl,h5,he⟩ := h.2
  obtain ⟨qs,hq,hn,h5',hf⟩ := hmax.2
  exact Nat.le_antisymm (he ▸ hmax.1 ps hp hl h5) (hf ▸ h.1 qs hq hn h5')

theorem odd_cover_maximum_formula (k : ℕ) : CoverExactOdd (k+1)
    (max (fivePrimeCoverMaximum (k+1)) (3*fivePrimeCoverMaximum k+2)) :=
  coverExactOdd_of_consecutive (fivePrimeCoverMaximum_exact k) (fivePrimeCoverMaximum_exact (k+1))

theorem paired_maximum_formula (k : ℕ) : GeneralPairedExact (k+2)
    (max (fivePrimeCoverMaximum (k+2)+1) (max (3*(fivePrimeCoverMaximum (k+1)+1))
      (6*(fivePrimeCoverMaximum k+1)))) :=
  generalPairedExact_of_consecutive (fivePrimeCoverMaximum_exact k)
    (fivePrimeCoverMaximum_exact (k+1)) (fivePrimeCoverMaximum_exact (k+2))

theorem paired_maximum_formula_positive {k n : ℕ} (hn : n ≠ 0)
    (hk : n.primeFactors.card = k+2) : pairedJacobsthal n ≤
    max (fivePrimeCoverMaximum (k+2)+1) (max (3*(fivePrimeCoverMaximum (k+1)+1))
      (6*(fivePrimeCoverMaximum k+1))) :=
  (paired_maximum_formula k).bound_all_positive hn hk

end TwinJacobsthal

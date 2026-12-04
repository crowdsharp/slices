import BrunTitchmarsh.PrunedEnumeration

/-! The prime-list coverage obligation and the exact connection between the
proved traversal and the squarefree coprime support of the Selberg sieve. -/
namespace BrunTitchmarsh

def PrimeListCovers (M W : ℕ) (ps : List ℕ) : Prop :=
  ∀ p, p ∈ ps ↔ p.Prime ∧ p ≤ W ∧ p.Coprime M

theorem primeListCovers_of_finite_check {M W : ℕ} {ps : List ℕ}
    (h : ps.toFinset = (Finset.range (W + 1)).filter (fun p => p.Prime ∧ p.Coprime M)) :
    PrimeListCovers M W ps := by
  intro p
  rw [← List.mem_toFinset, h, Finset.mem_filter, Finset.mem_range]
  simp only [Nat.lt_succ_iff, and_left_comm]

theorem PrimeListCovers.prime {M W : ℕ} {ps : List ℕ}
    (hc : PrimeListCovers M W ps) : ∀ p ∈ ps, p.Prime :=
  fun p hp => ((hc p).mp hp).1

theorem primeFactors_in_list_iff_coprime {M W n : ℕ} {ps : List ℕ}
    (hc : PrimeListCovers M W ps) (hW : n ≤ W) (hn : n ≠ 0) :
    (∀ p ∈ n.primeFactors, p ∈ ps) ↔ n.Coprime M := by
  constructor
  · intro hf
    apply Nat.coprime_of_dvd
    intro p hp hpn hpM
    have hmem := hf p (Nat.mem_primeFactors.mpr ⟨hp, hpn, hn⟩)
    have hcop := ((hc p).mp hmem).2.2
    exact (hp.coprime_iff_not_dvd.mp hcop) hpM
  · intro hcop p hp
    exact (hc p).mpr ⟨Nat.prime_of_mem_primeFactors hp,
      (Nat.le_of_mem_primeFactors hp).trans hW,
      hcop.of_dvd_left (Nat.dvd_of_mem_primeFactors hp)⟩

theorem prunedProducts_toFinset_eq_sieveSupport {M W : ℕ} {ps : List ℕ}
    (hc : PrimeListCovers M W ps) (hsort : ps.Pairwise (· < ·)) :
    (prunedProducts W ps).toFinset = sieveSupport M W := by
  ext n
  rw [List.mem_toFinset, mem_prunedProducts hc.prime hsort W n, mem_sieveSupport]
  constructor
  · rintro ⟨hW, hsq, hf⟩
    exact ⟨hW, hsq, (primeFactors_in_list_iff_coprime hc hW hsq.ne_zero).mp hf⟩
  · rintro ⟨hW, hsq, hcop⟩
    exact ⟨hW, hsq, (primeFactors_in_list_iff_coprime hc hW hsq.ne_zero).mpr hcop⟩

theorem prunedProducts_sum_eq_sieveSupport {M W : ℕ} {ps : List ℕ}
    (hc : PrimeListCovers M W ps) (hsort : ps.Pairwise (· < ·))
    {α : Type*} [AddCommMonoid α] (f : ℕ → α) :
    ((prunedProducts W ps).map f).sum = ∑ n ∈ sieveSupport M W, f n := by
  rw [← List.sum_toFinset f (prunedProducts_nodup hc.prime hsort W),
    prunedProducts_toFinset_eq_sieveSupport hc hsort]

theorem prunedProducts_length_eq_sieveSupport_card {M W : ℕ} {ps : List ℕ}
    (hc : PrimeListCovers M W ps) (hsort : ps.Pairwise (· < ·)) :
    (prunedProducts W ps).length = (sieveSupport M W).card := by
  rw [← prunedProducts_toFinset_eq_sieveSupport hc hsort,
    List.toFinset_card_of_nodup (prunedProducts_nodup hc.prime hsort W)]

end BrunTitchmarsh

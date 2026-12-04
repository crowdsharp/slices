import BrunTitchmarsh.SparsePrimeComputations
import BrunTitchmarsh.ExtendedPrimeList

/-! Trial division by a certified list of primes suffices below its squared bound. -/
namespace BrunTitchmarsh

theorem sparsePrimeTrial_iff {B n : ℕ} {ps : List ℕ}
    (hc : PrimeListCovers 1 B ps) (hB : n < (B+1)^2) :
    sparsePrimeTrial ps n = true ↔ n.Prime := by
  have hs : n.sqrt ≤ B := Nat.le_of_lt_succ (Nat.sqrt_lt'.mpr hB)
  simp only [sparsePrimeTrial, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hn, ht⟩
    apply Nat.prime_def_le_sqrt.mpr
    refine ⟨hn, fun d hd2 hdN hdn => ?_⟩
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
    have hple : p ≤ d := Nat.le_of_dvd (by omega) hpd
    have hpmem : p ∈ ps := (hc p).mpr ⟨hp, hple.trans (hdN.trans hs), Nat.coprime_one_right _⟩
    rcases ht p hpmem with h | h
    · have hlt := (hple.trans hdN).trans_lt (Nat.sqrt_lt_self hn)
      omega
    · exact h (hpd.trans hdn)
  · intro hn
    refine ⟨hn.two_le, fun p hpmem => ?_⟩
    by_cases h : n ≤ p
    · exact Or.inl h
    · exact Or.inr (Nat.prime_def_lt'.mp hn |>.2 p ((hc p).mp hpmem).1.two_le (by omega))

theorem sparsePrimeSegment_append (ps : List ℕ) (M a m n : ℕ) :
    sparsePrimeSegment ps M a (m+n) =
      sparsePrimeSegment ps M a m ++ sparsePrimeSegment ps M (a+m) n := by
  unfold sparsePrimeSegment
  rw [← List.range'_append_1 (s := a) (m := m) (n := n), List.filter_append]

theorem sparsePrimeSegment_blocks (ps : List ℕ) (M a len count : ℕ) :
    sparsePrimeSegment ps M a (count*len) =
      (List.range count).flatMap (fun i => sparsePrimeSegment ps M (a+i*len) len) := by
  induction count with
  | zero => simp [sparsePrimeSegment]
  | succ count ih =>
    rw [Nat.succ_mul, sparsePrimeSegment_append, ih, List.range_succ, List.flatMap_append]
    simp

theorem sparsePrimesThrough_eq_segment (ps : List ℕ) (M W : ℕ) :
    sparsePrimesThrough ps M W = sparsePrimeSegment ps M 0 (W+1) := by
  simp [sparsePrimesThrough, sparsePrimeSegment, List.range_eq_range']

theorem sparsePrimesThrough_covers {B W : ℕ} {ps : List ℕ}
    (hc : PrimeListCovers 1 B ps) (M : ℕ) (hB : W < (B+1)^2) :
    PrimeListCovers M W (sparsePrimesThrough ps M W) := by
  intro p
  simp only [sparsePrimesThrough, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, Nat.lt_succ_iff]
  constructor
  · rintro ⟨hpW, hp, hcop⟩
    exact ⟨(sparsePrimeTrial_iff hc (hpW.trans_lt hB)).mp hp, hpW, hcop⟩
  · rintro ⟨hp, hpW, hcop⟩
    exact ⟨hpW, (sparsePrimeTrial_iff hc (hpW.trans_lt hB)).mpr hp, hcop⟩

theorem sparsePrimesThrough_sorted (ps : List ℕ) (M W : ℕ) :
    (sparsePrimesThrough ps M W).Pairwise (· < ·) := by
  apply List.Pairwise.filter
  exact List.pairwise_lt_range

end BrunTitchmarsh

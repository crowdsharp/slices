import Goldbach.PrimeTableData

/-! Assemble independently checked blocks into the exported prime list and
identify its set, order and sums with the mathematical cutoff. -/
open scoped BigOperators
namespace Goldbach
namespace PrimeTable

def blockPrefix (blocks : ℕ → List ℕ) : ℕ → List ℕ
  | 0 => []
  | n+1 => blockPrefix blocks n ++ blocks n

theorem prefix_congr {f g : ℕ → List ℕ} {n : ℕ}
    (h : ∀ b < n, f b = g b) : blockPrefix f n = blockPrefix g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [blockPrefix, ih (fun b hb => h b (by omega)), h n (by omega)]

theorem prefix_checked (n : ℕ) :
    blockPrefix checkedBlock n = (List.range' 0 (100*n)).filter primeFlag := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [blockPrefix, ih]
    unfold checkedBlock
    rw [← List.filter_append]
    congr 1
    simpa only [zero_add, Nat.mul_succ] using
      (List.range'_append_1 (s := 0) (m := 100*n) (n := 100))

def sourcePrimes : List ℕ := blockPrefix sourceBlock 200

theorem sourcePrimes_eq_filter :
    sourcePrimes = (List.range' 0 20000).filter primeFlag :=
  (prefix_congr block_certificate).trans (prefix_checked 200)

theorem mem_sourcePrimes {p : ℕ} :
    p ∈ sourcePrimes ↔ p < 20000 ∧ 5 ≤ p ∧ p.Prime := by
  rw [sourcePrimes_eq_filter]
  simp only [List.mem_filter, List.mem_range'_1, zero_add, Nat.zero_le, true_and]
  constructor
  · rintro ⟨hp,hf⟩
    exact ⟨hp,(primeFlag_iff hp).mp hf⟩
  · rintro ⟨hp,h5,hprime⟩
    exact ⟨hp,(primeFlag_iff hp).mpr ⟨h5,hprime⟩⟩

theorem sourcePrimes_nodup : sourcePrimes.Nodup := by
  rw [sourcePrimes_eq_filter]
  exact List.Nodup.filter primeFlag List.nodup_range'

theorem sourcePrimes_sorted : sourcePrimes.Pairwise (· < ·) := by
  rw [sourcePrimes_eq_filter]
  exact List.Pairwise.filter primeFlag List.pairwise_lt_range'

theorem sourcePrimes_toFinset : sourcePrimes.toFinset = RankinSeries.Cutoff.primes 20000 := by
  ext p
  rw [List.mem_toFinset, mem_sourcePrimes]
  exact ArithmeticSupports.mem_roughPrimes.symm

theorem sum_sourcePrimes {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    (sourcePrimes.map f).sum = ∑ p ∈ RankinSeries.Cutoff.primes 20000, f p := by
  exact (List.sum_toFinset f sourcePrimes_nodup).symm.trans
    (congrArg (fun P : Finset ℕ => P.sum f) sourcePrimes_toFinset)

theorem filtered_sourcePrimes_toFinset {n : ℕ} (hn : n ≤ 20000) :
    (sourcePrimes.filter (fun p => decide (p < n))).toFinset = RankinSeries.Cutoff.primes n := by
  ext p
  simp only [List.mem_toFinset, List.mem_filter, mem_sourcePrimes, decide_eq_true_eq,
    RankinSeries.Cutoff.primes, ArithmeticSupports.mem_roughPrimes]
  constructor
  · rintro ⟨⟨_,h5,hprime⟩,hpn⟩
    exact ⟨hpn,h5,hprime⟩
  · rintro ⟨hpn,h5,hprime⟩
    exact ⟨⟨lt_of_lt_of_le hpn hn,h5,hprime⟩,hpn⟩

theorem sum_filtered_sourcePrimes {M : Type*} [AddCommMonoid M] (f : ℕ → M)
    {n : ℕ} (hn : n ≤ 20000) :
    ((sourcePrimes.filter (fun p => decide (p < n))).map f).sum =
      ∑ p ∈ RankinSeries.Cutoff.primes n, f p := by
  exact (List.sum_toFinset f (sourcePrimes_nodup.filter _)).symm.trans
    (congrArg (fun P : Finset ℕ => P.sum f) (filtered_sourcePrimes_toFinset hn))

end PrimeTable
end Goldbach

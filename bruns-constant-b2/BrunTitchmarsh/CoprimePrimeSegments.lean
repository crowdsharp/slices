import BrunTitchmarsh.CoprimePrimeComputations

namespace BrunTitchmarsh

theorem coprimePrimeSegment_append (P a m n : ℕ) :
    coprimePrimeSegment P a (m+n) =
      coprimePrimeSegment P a m ++ coprimePrimeSegment P (a+m) n := by
  unfold coprimePrimeSegment
  rw [← List.range'_append_1 (s := a) (m := m) (n := n),List.filter_append]

theorem coprimePrimeSegment_blocks (P a len count : ℕ) :
    coprimePrimeSegment P a (count*len) =
      (List.range count).flatMap (fun i => coprimePrimeSegment P (a+i*len) len) := by
  induction count with
  | zero => simp [coprimePrimeSegment]
  | succ count ih =>
    rw [Nat.succ_mul,coprimePrimeSegment_append,ih,List.range_succ,List.flatMap_append]
    simp

theorem coprimePrimeSegment_sorted (P a len : ℕ) :
    (coprimePrimeSegment P a len).Pairwise (· < ·) := by
  exact (List.pairwise_lt_range').filter _

end BrunTitchmarsh

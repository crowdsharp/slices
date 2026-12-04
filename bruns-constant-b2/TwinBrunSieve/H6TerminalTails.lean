import TwinBrunSieve.H6LocalMajorants
import TwinBrunSieve.PrimeSumTails

namespace TwinBrunSieve
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem h6PrimeExcess_summable : Summable (fun p : Nat.Primes => h6LocalExcess p) := by
  apply Summable.of_nonneg_of_le (fun p : Nat.Primes => h6LocalExcess_nonneg p)
    (fun p : Nat.Primes => h6LocalExcess_le_power p.property)
  exact (h6PowerMajorant_summable 6).subtype Nat.Prime

/-- The actual prime local excess has the stronger middle coefficient 30. -/
theorem h6PrimeExcess_tail_bound {N : ℕ} (hN : 0 < N) :
    (∑' p : {p : Nat.Primes // p ∉ primeCutoff N}, h6LocalExcess p.val) ≤
      h6TerminalBound 6 N := by
  have hs := natTailAfter_summable (h6PowerMajorant_summable 6) N
  have he : Function.Injective
      (fun p : {p : Nat.Primes // p ∉ primeCutoff N} => (p.val : ℕ)) := by
    intro p q h
    exact Subtype.ext (Subtype.ext h)
  have h : (∑' p : {p : Nat.Primes // p ∉ primeCutoff N}, h6LocalExcess p.val) ≤
      ∑' n : ℕ, natTailAfter (fun n => h6PowerMajorant 6 n) N n := by
    apply Summable.tsum_le_tsum_of_inj _ he _ _ (h6PrimeExcess_summable.subtype _) hs
    · intro n hn
      exact natTailAfter_nonneg
        (fun n => h6PowerMajorant_nonneg (by norm_num) (by positivity)) N n
    · intro p
      have hp : N < (p.val : ℕ) := by
        have h := p.property
        rw [mem_primeCutoff] at h
        omega
      simpa only [natTailAfter,if_pos hp] using h6LocalExcess_le_power p.val.property
  exact h.trans (h6PowerMajorant_tail_bound (by norm_num) hN)

end TwinBrunSieve

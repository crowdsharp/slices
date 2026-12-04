import Pass108.PrimeCheck
import Mathlib.Data.Nat.Prime.Factorial

namespace Subcubic.Pass110

theorem factorial_prime_test {p k : ℕ} (hk : k < p) (h2 : 2 ≤ p) (hs : p ≤ k^2) :
    p.Prime ↔ Nat.gcd p (Nat.factorial k) = 1 := by
  refine ⟨fun hp => ?_,Pass108.prime_of_factorial_coprime h2 hs⟩
  exact hp.coprime_iff_not_dvd.mpr (fun h => (not_le_of_gt hk) (hp.dvd_factorial.mp h))

theorem checkPrime_complete {p : ℕ} (hb : p ≤ 448^2) :
    Pass108.checkPrime p = true ↔ p.Prime := by
  refine ⟨Pass108.checkPrime_sound,fun hp => ?_⟩
  unfold Pass108.checkPrime
  split
  · exact decide_eq_true hp
  split
  · exact decide_eq_true ((factorial_prime_test (k:=22) (by omega) hp.two_le (by omega)).mp hp)
  · exact decide_eq_true ⟨hb,(factorial_prime_test (k:=448) (by omega) hp.two_le hb).mp hp⟩

/-- The second branch covers the full 20-million Oppermann certificate. -/
def primeFlag (n : ℕ) : Bool :=
  if n ≤ 448^2 then Pass108.checkPrime n else decide (Nat.gcd n (Nat.factorial 4473) = 1)

theorem primeFlag_spec {n : ℕ} (hn : n ≤ 20000000) : primeFlag n = true ↔ n.Prime := by
  unfold primeFlag
  split
  · exact checkPrime_complete (by assumption)
  · rw [decide_eq_true_eq]
    exact (factorial_prime_test (k:=4473) (by omega) (by omega) (by omega)).symm

end Subcubic.Pass110

import Oppermann.Bridge
import Mathlib.Data.Nat.Factorial.Basic

namespace Subcubic.Pass108

/-- A composite number at most k² shares a factor with k!. -/
theorem prime_of_factorial_coprime {n k : ℕ} (hn : 2 ≤ n) (hs : n ≤ k^2)
    (hc : Nat.gcd n (Nat.factorial k) = 1) : n.Prime := by
  by_contra hp
  have hsq := (Nat.minFac_sq_le_self (by omega : 0 < n) hp).trans hs
  have hle : n.minFac ≤ k := by nlinarith
  have hf := Nat.minFac_prime (by omega : n ≠ 1)
  have hd := Nat.dvd_gcd (Nat.minFac_dvd n) (Nat.dvd_factorial hf.pos hle)
  rw [hc, Nat.dvd_one] at hd
  have := hf.two_le
  omega

def checkPrime (n : ℕ) : Bool :=
  if n ≤ 22 then decide n.Prime
  else if n ≤ 484 then decide (Nat.gcd n (Nat.factorial 22) = 1)
  else decide (n ≤ 448^2 ∧ Nat.gcd n (Nat.factorial 448) = 1)

theorem checkPrime_sound {n : ℕ} (h : checkPrime n = true) : n.Prime := by
  unfold checkPrime at h
  split at h
  · exact of_decide_eq_true h
  · split at h
    · apply prime_of_factorial_coprime (k:=22) (by omega) (by omega) (of_decide_eq_true h)
    · obtain ⟨hb,hg⟩ := of_decide_eq_true h
      exact prime_of_factorial_coprime (by omega) hb hg

end Subcubic.Pass108

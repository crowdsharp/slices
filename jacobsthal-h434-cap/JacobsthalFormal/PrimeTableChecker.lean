import JacobsthalFormal.PrimeSequence

namespace JacobsthalFormal

def checkPrimeGap (p q : ℕ) : Bool :=
  (List.range (q - p - 1)).all (fun k => !(decide (Nat.Prime (p + 1 + k))))

/-- A checked gap with prime endpoints identifies the actual next indexed prime. -/
theorem primeAt_next_gap {i p q : ℕ} (hprev : primeAt i = p)
    (hq : Nat.Prime q) (hpq : p < q) (hg : checkPrimeGap p q = true) :
    primeAt (i + 1) = q := by
  have hp : Nat.Prime p := hprev ▸ primeAt_prime i
  have hc : Nat.count Nat.Prime p = i := by rw [← hprev, primeAt_count]
  have hz : Nat.count (fun k => Nat.Prime (p + 1 + k)) (q - p - 1) = 0 := by
    apply Nat.count_iff_forall_not.mpr
    intro k hk
    have h := List.all_eq_true.mp hg k (List.mem_range.mpr hk)
    intro hpk
    simp [hpk] at h
  have hcount : Nat.count Nat.Prime q = i + 1 := by
    rw [show q = (p + 1) + (q - p - 1) by omega, Nat.count_add, hz,
      Nat.count_succ, if_pos hp, hc, Nat.add_zero]
  have h := primeAt_of_prime hq
  rwa [hcount] at h

end JacobsthalFormal

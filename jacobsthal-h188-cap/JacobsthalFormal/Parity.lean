import JacobsthalFormal.Periodicity

namespace JacobsthalFormal
open JacobsthalLean

theorem intCoprime_mul_of_coprime (c Q : ℕ) (hc : Nat.Coprime c Q) (t : ℤ) :
    intCoprime ((c : ℤ) * t) Q = intCoprime t Q := by
  apply Bool.eq_iff_iff.mpr
  simp only [intCoprime, beq_iff_eq]
  change Nat.Coprime (((c : ℤ) * t).natAbs) Q ↔ Nat.Coprime t.natAbs Q
  rw [Int.natAbs_mul, Int.natAbs_ofNat, Nat.coprime_mul_iff_left]
  exact and_iff_right hc

theorem intCoprime_even (Q : ℕ) (t : ℤ) : intCoprime (2 * t) (2 * Q) = false := by
  simp only [intCoprime, Int.natAbs_mul]
  change ((2 * t.natAbs).gcd (2 * Q) == 1) = false
  rw [Nat.gcd_mul_left]
  simp

/-- Multiplication by the inverse of 2 phases the odd positions into consecutive residues. -/
theorem intCoprime_odd (Q : ℕ) (hQ : Odd Q) (t : ℤ) :
    intCoprime (2 * t - 1) (2 * Q) = intCoprime (t + (Q / 2 : ℕ)) Q := by
  have hodd : Nat.Coprime (2 * t - 1).natAbs 2 := by
    rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
    intro h
    obtain ⟨k, hk⟩ := Int.natCast_dvd.mpr h
    omega
  have hmod : intCoprime (2 * t - 1) Q = intCoprime (2 * (t + (Q / 2 : ℕ))) Q := by
    apply intCoprime_congr
    obtain ⟨k, hk⟩ := hQ
    have he : Q / 2 = k := by omega
    refine ⟨-1, ?_⟩
    push_cast
    omega
  calc
    intCoprime (2 * t - 1) (2 * Q) = intCoprime (2 * t - 1) Q := by
      apply Bool.eq_iff_iff.mpr
      simp only [intCoprime, beq_iff_eq]
      change Nat.Coprime (2 * t - 1).natAbs (2 * Q) ↔ Nat.Coprime (2 * t - 1).natAbs Q
      rw [Nat.coprime_mul_iff_right]
      exact and_iff_right hodd
    _ = intCoprime (2 * (t + (Q / 2 : ℕ))) Q := hmod
    _ = intCoprime (t + (Q / 2 : ℕ)) Q := intCoprime_mul_of_coprime 2 Q hQ.coprime_two_left _

theorem coprimeCount_parity_even (Q : ℕ) (hQ : Odd Q) (a : ℤ) (n : ℕ) :
    coprimeCount (2 * Q) (2 * a) (2 * n) = coprimeCount Q (a + (Q / 2 : ℕ)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      coprimeCount_succ, coprimeCount_succ, ih, coprimeCount_succ]
    have he : intCoprime (2 * a + Int.ofNat (2 * n + 1 + 1)) (2 * Q) = false := by
      convert intCoprime_even Q (a + (n + 1 : ℕ)) using 1 <;>
        simp only [Int.ofNat_eq_coe, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] <;>
        congr 1 <;> ring
    have ho : intCoprime (2 * a + Int.ofNat (2 * n + 1)) (2 * Q) =
        intCoprime (a + (Q / 2 : ℕ) + Int.ofNat (n + 1)) Q := by
      convert intCoprime_odd Q hQ (a + (n + 1 : ℕ)) using 1 <;>
        simp only [Int.ofNat_eq_coe, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] <;>
        congr 1 <;> ring
    simp only [he, ho, Bool.false_eq_true, ite_false, Nat.add_zero]

theorem coprimeCount_parity_odd (Q : ℕ) (hQ : Odd Q) (a : ℤ) (n : ℕ) :
    coprimeCount (2 * Q) (2 * a - 1) (2 * n) = coprimeCount Q (a + (Q / 2 : ℕ)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega,
      coprimeCount_succ, coprimeCount_succ, ih, coprimeCount_succ]
    have he : intCoprime (2 * a - 1 + Int.ofNat (2 * n + 1)) (2 * Q) = false := by
      convert intCoprime_even Q (a + (n : ℕ)) using 1 <;>
        simp only [Int.ofNat_eq_coe, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] <;>
        congr 1 <;> ring
    have ho : intCoprime (2 * a - 1 + Int.ofNat (2 * n + 1 + 1)) (2 * Q) =
        intCoprime (a + (Q / 2 : ℕ) + Int.ofNat (n + 1)) Q := by
      convert intCoprime_odd Q hQ (a + (n + 1 : ℕ)) using 1 <;>
        simp only [Int.ofNat_eq_coe, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] <;>
        congr 1 <;> ring
    simp only [he, ho, Bool.false_eq_true, ite_false, Nat.add_zero]

/-- The exact count identity for every integer start, including negative starts. -/
theorem coprimeCount_parity (Q : ℕ) (hQ : Odd Q) (A : ℤ) (n : ℕ) :
    coprimeCount (2 * Q) A (2 * n) = coprimeCount Q ((A + 1) / 2 + (Q / 2 : ℕ)) n := by
  have hA : A = 2 * ((A + 1) / 2) ∨ A = 2 * ((A + 1) / 2) - 1 := by omega
  rcases hA with h | h
  · conv_lhs => rw [h]
    exact coprimeCount_parity_even Q hQ _ n
  · conv_lhs => rw [h]
    exact coprimeCount_parity_odd Q hQ _ n

/-- Lemma 2.1 in an envelope form that avoids separately choosing a minimum. -/
theorem lower_parity_iff (Q : ℕ) (hQ : Odd Q) (n v : ℕ) :
    Lower (2 * Q) (2 * n) v ↔ Lower Q n v := by
  constructor
  · intro h b
    have hb := h (2 * (b - (Q / 2 : ℕ)))
    rw [coprimeCount_parity_even Q hQ] at hb
    simpa using hb
  · intro h A
    rw [coprimeCount_parity Q hQ]
    exact h _

theorem upper_parity_iff (Q : ℕ) (hQ : Odd Q) (n v : ℕ) :
    Upper (2 * Q) (2 * n) v ↔ Upper Q n v := by
  constructor
  · intro h b
    have hb := h (2 * (b - (Q / 2 : ℕ)))
    rw [coprimeCount_parity_even Q hQ] at hb
    simpa using hb
  · intro h A
    rw [coprimeCount_parity Q hQ]
    exact h _

theorem jacobsthal_of_odd_lower {Q n : ℕ} (hQ : Odd Q) (h : Lower Q n 1) :
    IsJacobsthalBound (2 * Q) (2 * n) :=
  jacobsthal_of_lower ((lower_parity_iff Q hQ n 1).mpr h)

end JacobsthalFormal

import JacobsthalFormal.Envelopes

namespace JacobsthalFormal
open JacobsthalLean

theorem intCoprime_congr (Q : ℕ) {a b : ℤ} (h : (Q : ℤ) ∣ a - b) :
    intCoprime a Q = intCoprime b Q := by
  have hd (a b : ℤ) (hab : (Q : ℤ) ∣ a - b) :
      Nat.gcd a.natAbs Q ∣ Nat.gcd b.natAbs Q := by
    apply Nat.dvd_gcd _ (Nat.gcd_dvd_right _ _)
    apply Int.natCast_dvd.mp
    have ha : (Nat.gcd a.natAbs Q : ℤ) ∣ a :=
      Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hQ : (Nat.gcd a.natAbs Q : ℤ) ∣ (Q : ℤ) := by
      exact_mod_cast Nat.gcd_dvd_right a.natAbs Q
    have hh := dvd_trans hQ hab
    simpa using dvd_sub ha hh
  have he := Nat.dvd_antisymm (hd a b h) (hd b a (by simpa using dvd_neg.mpr h))
  simp only [intCoprime, he]

theorem intCoprime_add_modulus (Q : ℕ) (a : ℤ) :
    intCoprime (a + Q) Q = intCoprime a Q := by
  apply intCoprime_congr
  simp

theorem coprimeCount_periodic (Q : ℕ) (a : ℤ) (n : ℕ) :
    coprimeCount Q (a + Q) n = coprimeCount Q a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [coprimeCount_succ, coprimeCount_succ, ih]
    have he : intCoprime (a + Q + Int.ofNat (n + 1)) Q =
        intCoprime (a + Int.ofNat (n + 1)) Q := intCoprime_congr Q (by simp)
    simp only [he]

theorem coprimeCount_congr (Q : ℕ) {a b : ℤ} (h : (Q : ℤ) ∣ a - b) (n : ℕ) :
    coprimeCount Q a n = coprimeCount Q b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [coprimeCount_succ, coprimeCount_succ, ih,
      intCoprime_congr Q (a := a + Int.ofNat (n + 1)) (b := b + Int.ofNat (n + 1))
        (by simpa using h)]

theorem coprimeCount_mod_start (Q : ℕ) (a : ℤ) (n : ℕ) :
    coprimeCount Q a n = coprimeCount Q (a % Q) n := by
  apply coprimeCount_congr
  refine ⟨a / Q, ?_⟩
  have h := Int.emod_add_ediv a Q
  omega

/-- Only the finite set of starts `0,...,Q-1` is needed, including for negative translates. -/
theorem lower_iff_residues {Q n v : ℕ} (hQ : 0 < Q) :
    Lower Q n v ↔ ∀ a : ℕ, a < Q → v ≤ coprimeCount Q a n := by
  constructor
  · intro h a _; exact h a
  · intro h a
    rw [coprimeCount_mod_start]
    have hp : (0 : ℤ) < Q := by exact_mod_cast hQ
    have hlo := Int.emod_nonneg a hp.ne'
    have hhi := Int.emod_lt_of_pos a hp
    have hh := h (a % Q).toNat (by omega)
    simpa only [Int.toNat_of_nonneg hlo] using hh

theorem upper_iff_residues {Q n v : ℕ} (hQ : 0 < Q) :
    Upper Q n v ↔ ∀ a : ℕ, a < Q → coprimeCount Q a n ≤ v := by
  constructor
  · intro h a _; exact h a
  · intro h a
    rw [coprimeCount_mod_start]
    have hp : (0 : ℤ) < Q := by exact_mod_cast hQ
    have hlo := Int.emod_nonneg a hp.ne'
    have hhi := Int.emod_lt_of_pos a hp
    have hh := h (a % Q).toNat (by omega)
    simpa only [Int.toNat_of_nonneg hlo] using hh

theorem coprimeCount_full_period_shift (Q : ℕ) (a : ℤ) :
    coprimeCount Q (a + 1) Q = coprimeCount Q a Q := by
  have h := coprimeCount_add Q a 1 Q
  have he : intCoprime (a + Int.ofNat (Q + 1)) Q = intCoprime (a + 1) Q := by
    apply intCoprime_congr
    simp
  rw [Nat.add_comm 1 Q, coprimeCount_succ] at h
  simp only [coprimeCount_succ, coprimeCount_zero, Nat.zero_add,
    Int.ofNat_eq_coe, Nat.cast_one] at h
  simp only [Int.ofNat_eq_coe] at he
  simp only [he] at h
  omega

theorem coprimeCount_full_period (Q : ℕ) (a : ℤ) :
    coprimeCount Q a Q = coprimeCount Q 0 Q := by
  by_cases hQ : Q = 0
  · subst Q; rfl
  have hn (b : ℕ) : coprimeCount Q b Q = coprimeCount Q 0 Q := by
    induction b with
    | zero => rfl
    | succ b ih =>
      simpa only [Nat.cast_add, Nat.cast_one] using (coprimeCount_full_period_shift Q b).trans ih
  rw [coprimeCount_mod_start]
  have hlo := Int.emod_nonneg a (show (Q : ℤ) ≠ 0 by exact_mod_cast hQ)
  simpa only [Int.toNat_of_nonneg hlo] using hn (a % Q).toNat

theorem coprimeCount_full_periods (Q : ℕ) (a : ℤ) (k : ℕ) :
    coprimeCount Q a (k * Q) = k * coprimeCount Q 0 Q := by
  induction k with
  | zero => simp [coprimeCount_zero]
  | succ k ih =>
    rw [Nat.succ_mul, coprimeCount_add, ih,
      coprimeCount_full_period Q (a + Int.ofNat (k * Q)), Nat.succ_mul]

/-- Exact whole-period/remainder formula, with no bound on the window length. -/
theorem coprimeCount_div_mod (Q : ℕ) (a : ℤ) (n : ℕ) :
    coprimeCount Q a n = (n / Q) * coprimeCount Q 0 Q + coprimeCount Q a (n % Q) := by
  have hn : n = (n / Q) * Q + n % Q := by
    simpa only [Nat.mul_comm] using (Nat.div_add_mod n Q).symm
  conv_lhs => rw [hn, coprimeCount_add, coprimeCount_full_periods]
  have he : coprimeCount Q (a + Int.ofNat (n / Q * Q)) (n % Q) =
      coprimeCount Q a (n % Q) := by
    apply coprimeCount_congr
    refine ⟨(n / Q : ℕ), ?_⟩
    simp [mul_comm]
  rw [he]

theorem lower_period_extension {Q n v : ℕ} (h : Lower Q (n % Q) v) :
    Lower Q n ((n / Q) * coprimeCount Q 0 Q + v) := by
  intro a
  rw [coprimeCount_div_mod Q a n]
  exact Nat.add_le_add_left (h a) _

theorem upper_period_extension {Q n v : ℕ} (h : Upper Q (n % Q) v) :
    Upper Q n ((n / Q) * coprimeCount Q 0 Q + v) := by
  intro a
  rw [coprimeCount_div_mod Q a n]
  exact Nat.add_le_add_left (h a) _

end JacobsthalFormal

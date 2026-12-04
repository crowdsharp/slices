import TwinJacobsthal.TwinCondensation

/-! Coupled residues for the twin function. The spacing is the inverse of 3,
not two independently chosen residues. -/
namespace TwinJacobsthal

theorem prime_coprime_six {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h3 : p ≠ 3) :
    Nat.Coprime 6 p := by
  have hp2 := (Nat.coprime_primes hp Nat.prime_two).mpr h2
  have hp3 := (Nat.coprime_primes hp Nat.prime_three).mpr h3
  exact ((Nat.coprime_mul_iff_right).mpr ⟨hp2, hp3⟩).symm

/-- The two centered roots are plus and minus 6 inverse. -/
theorem twin_center_roots {p : ℕ} (hp : Nat.Coprime 6 p) (k : ℤ) :
    ((p : ℤ) ∣ 6 * k - 1 ↔ k % p = Nat.gcdA 6 p % p) ∧
    ((p : ℤ) ∣ 6 * k + 1 ↔ k % p = -Nat.gcdA 6 p % p) := by
  constructor
  · have h := affine_residue_iff hp (-1) k 0
    rw [Int.dvd_iff_emod_eq_zero]
    convert h using 1 <;> simp [sub_eq_add_neg, add_comm]
  · have h := affine_residue_iff hp 1 k 0
    rw [Int.dvd_iff_emod_eq_zero]
    convert h using 1 <;> simp [add_comm]

/-- The distance between the two roots is exactly 3 inverse modulo p. -/
theorem twin_root_spacing {p : ℕ} (h6 : Nat.Coprime 6 p) (h3 : Nat.Coprime 3 p) :
    (2 * Nat.gcdA 6 p) % p = Nat.gcdA 3 p % p := by
  have hi : Int.ModEq (p : ℤ) (6 * Nat.gcdA 6 p) 1 := by
    simpa only [h6.gcd_eq_one, Nat.cast_one] using Int.gcd_a_modEq 6 p
  have h := (affine_residue_iff h3 0 (2 * Nat.gcdA 6 p) 1).mp (by
    change (0 + (3 : ℤ) * (2 * Nat.gcdA 6 p)) % p = 1 % p
    have he : 0 + (3 : ℤ) * (2 * Nat.gcdA 6 p) = 6 * Nat.gcdA 6 p := by ring
    rw [he]
    exact hi)
  simpa using h

/-- Exactly one translated chord is available at each prime. -/
def TwinChordHit (ps : List ℕ) (c : ℕ → ℤ) (x : ℤ) : Prop :=
  ∃ p ∈ ps, x % p = c p % p ∨ x % p = (c p + Nat.gcdA 3 p) % p

/-- The coupled covering problem in Proposition 2.1(3). -/
def TwinCoverable (ps : List ℕ) (M : ℕ) : Prop :=
  ∃ c : ℕ → ℤ, ∀ q : ℕ, 1 ≤ q → q ≤ M → TwinChordHit ps c q

/-- The fixed centered twin predicate has the two roots with the stated spacing. -/
theorem not_condensedTwinGood_iff_roots {ps : List ℕ} (hps : PrimeSupport ps)
    (h2 : 2 ∉ ps) (h3 : 3 ∉ ps) (k : ℤ) :
    ¬ CondensedTwinGood ps.prod k ↔
    ∃ p ∈ ps, k % p = Nat.gcdA 6 p % p ∨ k % p = -Nat.gcdA 6 p % p := by
  classical
  have hr (p : ℕ) (hp : p ∈ ps) := twin_center_roots
    (prime_coprime_six (hps.2 p hp)
      (by intro he; subst p; exact h2 hp) (by intro he; subst p; exact h3 hp)) k
  unfold CondensedTwinGood PairGood
  rw [gcd_primeProduct_eq_one_iff hps, gcd_primeProduct_eq_one_iff hps]
  constructor
  · intro hn
    by_contra hf
    apply hn
    constructor
    · intro p hp hd; exact hf ⟨p, hp, Or.inl ((hr p hp).1.mp hd)⟩
    · intro p hp hd; exact hf ⟨p, hp, Or.inr ((hr p hp).2.mp hd)⟩
  · rintro ⟨p, hp, hu | hv⟩ ⟨ha, hb⟩
    · exact ha p hp ((hr p hp).1.mpr hu)
    · exact hb p hp ((hr p hp).2.mpr hv)

/-- Translating the centered sieve gives the prescribed chord at each prime. -/
theorem translated_twin_roots {ps : List ℕ} (hps : PrimeSupport ps)
    (h2 : 2 ∉ ps) (h3 : 3 ∉ ps) (a x : ℤ) :
    ¬ CondensedTwinGood ps.prod (a + x) ↔
      TwinChordHit ps (fun p => -Nat.gcdA 6 p - a) x := by
  have hs (p : ℕ) (hp : p ∈ ps) :
      Int.ModEq (p : ℤ) (-Nat.gcdA 6 p - a + Nat.gcdA 3 p) (Nat.gcdA 6 p - a) := by
    have hp2 : p ≠ 2 := by intro he; subst p; exact h2 hp
    have hp3 : p ≠ 3 := by intro he; subst p; exact h3 hp
    have hsp := twin_root_spacing (prime_coprime_six (hps.2 p hp) hp2 hp3)
      ((Nat.coprime_primes (hps.2 p hp) Nat.prime_three).mpr hp3).symm
    have hh := (show Int.ModEq (p : ℤ) (Nat.gcdA 3 p) (2 * Nat.gcdA 6 p) from hsp.symm).add_left
      (-Nat.gcdA 6 p - a)
    convert hh using 1
    ring
  rw [not_condensedTwinGood_iff_roots hps h2 h3]
  constructor
  · rintro ⟨p, hp, hu | hv⟩
    · refine ⟨p, hp, Or.inr ?_⟩
      have hh := (show Int.ModEq (p : ℤ) (a + x) (Nat.gcdA 6 p) from hu).sub_right a
      have hh' : Int.ModEq (p : ℤ) x (Nat.gcdA 6 p - a) := by
        simpa only [add_sub_cancel_left] using hh
      exact hh'.trans (hs p hp).symm
    · refine ⟨p, hp, Or.inl ?_⟩
      simpa only [add_sub_cancel_left] using
        (show Int.ModEq (p : ℤ) (a + x) (-Nat.gcdA 6 p) from hv).sub_right a
  · rintro ⟨p, hp, hu | hv⟩
    · refine ⟨p, hp, Or.inr ?_⟩
      simpa only [add_sub_cancel] using
        (show Int.ModEq (p : ℤ) x (-Nat.gcdA 6 p - a) from hu).add_left a
    · refine ⟨p, hp, Or.inl ?_⟩
      have hh := (show Int.ModEq (p : ℤ) x (-Nat.gcdA 6 p - a + Nat.gcdA 3 p) from hv).trans
        (hs p hp)
      simpa only [add_sub_cancel] using hh.add_left a

end TwinJacobsthal

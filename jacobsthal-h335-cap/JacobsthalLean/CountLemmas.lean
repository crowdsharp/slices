import JacobsthalLean.CoprimeCount

namespace JacobsthalLean

theorem coprimeCountAux_acc (Q : Nat) (a : Int) (n acc : Nat) :
    coprimeCountAux Q a n acc = coprimeCountAux Q a n 0 + acc := by
  induction n generalizing acc with
  | zero => simp [coprimeCountAux]
  | succ n ih =>
    simp only [coprimeCountAux]
    rw [ih, ih (0 + (if intCoprime (a + Int.ofNat (n + 1)) Q then 1 else 0))]
    omega

theorem coprimeCount_zero (Q : Nat) (a : Int) : coprimeCount Q a 0 = 0 := rfl

theorem coprimeCount_succ (Q : Nat) (a : Int) (n : Nat) :
    coprimeCount Q a (n + 1) = coprimeCount Q a n +
      (if intCoprime (a + Int.ofNat (n + 1)) Q then 1 else 0) := by
  simp only [coprimeCount, coprimeCountAux]
  simpa only [Nat.zero_add] using coprimeCountAux_acc Q a n (if intCoprime (a + Int.ofNat (n + 1)) Q then 1 else 0)

theorem coprimeCount_le_length (Q : Nat) (a : Int) (n : Nat) :
    coprimeCount Q a n ≤ n := by
  induction n with
  | zero => simp [coprimeCount_zero]
  | succ n ih =>
    rw [coprimeCount_succ]
    split <;> omega

theorem coprimeCount_length_mono (Q : Nat) (a : Int) {m n : Nat} (h : m ≤ n) :
    coprimeCount Q a m ≤ coprimeCount Q a n := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    subst m
    exact Nat.le_refl _
  | succ n ih =>
    by_cases heq : m = n + 1
    · subst m; exact Nat.le_refl _
    · have hm : m ≤ n := by omega
      have hh := ih hm
      rw [coprimeCount_succ]
      omega

theorem intCoprime_of_dvd {D Q : Nat} (h : D ∣ Q) {a : Int}
    (ha : intCoprime a Q = true) : intCoprime a D = true := by
  simp only [intCoprime, beq_iff_eq] at *
  have hd := Nat.gcd_dvd_gcd_of_dvd_right a.natAbs h
  rw [ha] at hd
  exact Nat.eq_one_of_dvd_one hd

theorem coprimeCount_divisor_mono {D Q : Nat} (h : D ∣ Q) (a : Int) (n : Nat) :
    coprimeCount Q a n ≤ coprimeCount D a n := by
  induction n with
  | zero => simp [coprimeCount_zero]
  | succ n ih =>
    rw [coprimeCount_succ, coprimeCount_succ]
    cases hc : intCoprime (a + Int.ofNat (n + 1)) Q with
    | false => simp only [hc, Bool.false_eq_true, ite_false, Nat.add_zero]; omega
    | true =>
      have hd := intCoprime_of_dvd h hc
      simp only [hc, hd, ite_true]
      omega

theorem IsJacobsthalBound.length_mono {m G G' : Nat}
    (h : IsJacobsthalBound m G) (hG : G ≤ G') : IsJacobsthalBound m G' := by
  constructor
  · have hp := h.1
    omega
  · intro a
    exact Nat.le_trans (h.2 a) (coprimeCount_length_mono m a hG)

theorem IsJacobsthalBound.of_dvd {D Q G : Nat}
    (h : D ∣ Q) (hQ : IsJacobsthalBound Q G) : IsJacobsthalBound D G := by
  exact ⟨hQ.1, fun a => Nat.le_trans (hQ.2 a) (coprimeCount_divisor_mono h a G)⟩

/-- Splitting a window into consecutive pieces preserves the exact count. -/
theorem coprimeCount_add (Q : Nat) (a : Int) (n k : Nat) :
    coprimeCount Q a (n + k) = coprimeCount Q a n + coprimeCount Q (a + Int.ofNat n) k := by
  induction k with
  | zero => simp [coprimeCount_zero]
  | succ k ih =>
    rw [show n + (k + 1) = (n + k) + 1 by omega, coprimeCount_succ, ih,
      coprimeCount_succ]
    have hi : a + Int.ofNat (n + k + 1) = (a + Int.ofNat n) + Int.ofNat (k + 1) := by simp only [Int.ofNat_eq_coe]; omega
    rw [hi]
    omega

/-- An exact count is positive precisely when the interval contains a witness. -/
theorem coprimeCount_pos_iff (Q : Nat) (a : Int) (n : Nat) :
    0 < coprimeCount Q a n ↔
      ∃ r : Nat, 1 ≤ r ∧ r ≤ n ∧ intCoprime (a + Int.ofNat r) Q = true := by
  induction n with
  | zero =>
    constructor
    · intro h; simp [coprimeCount_zero] at h
    · rintro ⟨r, h1, h0, _⟩; omega
  | succ n ih =>
    rw [coprimeCount_succ]
    constructor
    · intro hp
      by_cases hc : intCoprime (a + Int.ofNat (n + 1)) Q = true
      · exact ⟨n + 1, by omega, by omega, hc⟩
      · simp only [hc, ite_false, Nat.add_zero] at hp
        obtain ⟨r, hr, hn, hg⟩ := ih.mp hp
        exact ⟨r, hr, by omega, hg⟩
    · rintro ⟨r, hr, hn, hg⟩
      by_cases he : r = n + 1
      · subst r
        simp only [hg, ite_true]
        omega
      · have hn' : r ≤ n := by omega
        have hp := ih.mpr ⟨r, hr, hn', hg⟩
        omega

/-- This reformulation connects the implementation to an actual coprime witness,
    universally over all integer starting points, including negative ones. -/
theorem isJacobsthalBound_iff (Q G : Nat) :
    IsJacobsthalBound Q G ↔ 1 ≤ G ∧ ∀ a : Int,
      ∃ r : Nat, 1 ≤ r ∧ r ≤ G ∧ Nat.gcd (a + Int.ofNat r).natAbs Q = 1 := by
  constructor
  · intro h
    refine ⟨h.1, fun a => ?_⟩
    have hw := (coprimeCount_pos_iff Q a G).mp (h.2 a)
    simpa only [intCoprime, beq_iff_eq] using hw
  · intro h
    refine ⟨h.1, fun a => ?_⟩
    apply (coprimeCount_pos_iff Q a G).mpr
    simpa only [intCoprime, beq_iff_eq] using h.2 a

end JacobsthalLean

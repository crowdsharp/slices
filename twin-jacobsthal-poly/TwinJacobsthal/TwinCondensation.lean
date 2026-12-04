import TwinJacobsthal.IntervalLength
import TwinJacobsthal.PrimeCondensation
import TwinJacobsthal.LocalResidues
import TwinJacobsthal.Goldbach

namespace TwinJacobsthal

/-- Coprimality to a product separates into the two factors. -/
theorem pairGood_mul (m n : ℕ) (a b : ℤ) :
    PairGood (m * n) a b ↔ PairGood m a b ∧ PairGood n a b := by
  have hf (x : ℤ) : Int.gcd x (m * n : ℕ) = 1 ↔
      Int.gcd x m = 1 ∧ Int.gcd x n = 1 := by
    change Nat.Coprime x.natAbs (m * n) ↔ Nat.Coprime x.natAbs m ∧ Nat.Coprime x.natAbs n
    exact Nat.coprime_mul_iff_right
  unfold PairGood
  rw [hf a, hf b]
  aesop

/-- The two-gcd formulation agrees with the manuscript's product formulation. -/
theorem pairGood_iff_gcd_product (m : ℕ) (a b : ℤ) :
    PairGood m a b ↔ Int.gcd (a * b) m = 1 := by
  unfold PairGood
  change (Nat.Coprime a.natAbs m ∧ Nat.Coprime b.natAbs m) ↔
    Nat.Coprime (a * b).natAbs m
  rw [Int.natAbs_mul, Nat.coprime_mul_iff_left]

/-- Positions of twin pairs coprime to m. -/
def TwinGood (m : ℕ) (x : ℤ) : Prop := PairGood m x (x + 2)

/-- The natural condensed twin predicate on the center coordinate k. -/
def CondensedTwinGood (Q : ℕ) (k : ℤ) : Prop :=
  PairGood Q (6 * k - 1) (6 * k + 1)

/-- Exact pointwise modulo-six reduction, before any optimization. -/
theorem twinGood_six_iff_stretch (Q : ℕ) (x : ℤ) :
    TwinGood (6 * Q) x ↔ Stretch 6 (-1) (CondensedTwinGood Q) x := by
  rw [TwinGood, pairGood_mul, twin_mod_six]
  constructor
  · rintro ⟨hx, hg⟩
    let k := (x + 1) / 6
    have he : x = -1 + 6 * k := by
      have := Int.ediv_add_emod (x + 1) 6
      dsimp [k]
      omega
    refine ⟨k, he, ?_⟩
    unfold CondensedTwinGood
    convert hg using 1 <;> omega
  · rintro ⟨k, rfl, hg⟩
    refine ⟨by omega, ?_⟩
    unfold CondensedTwinGood at hg
    convert hg using 1 <;> omega

theorem twinGood_six_eq_stretch (Q : ℕ) :
    TwinGood (6 * Q) = Stretch 6 (-1) (CondensedTwinGood Q) := by
  funext x
  exact propext (twinGood_six_iff_stretch Q x)

theorem twin_intervalBound_of_pairedBound {m L : ℕ} (h : PairedBound m L) :
    IntervalBound (TwinGood m) L := by
  intro a
  obtain ⟨q, hq, hqL, hg⟩ := h.2 a (a + 2) (by omega)
  refine ⟨q, hq, hqL, ?_⟩
  simpa only [TwinGood, PairGood, add_assoc, add_comm, add_left_comm] using hg

/-- The actual twin Jacobsthal function, on the manuscript's squarefree domain. -/
noncomputable def twinJacobsthal (m : ℕ) : ℕ := intervalLength (TwinGood m)

noncomputable def condensedTwinLength (Q : ℕ) : ℕ := intervalLength (CondensedTwinGood Q)

theorem twinJacobsthal_exact {m : ℕ} (hm : Squarefree m) :
    IntervalExact (TwinGood m) (twinJacobsthal m) := by
  obtain ⟨L, hL⟩ := exists_pairedBound_of_squarefree hm
  exact intervalLength_exact ⟨L, twin_intervalBound_of_pairedBound hL⟩

/-- Existence for the condensed twin predicate follows from the full period. -/
theorem condensedTwin_exists {ps : List ℕ} (hps : PrimeSupport ps)
    (h2 : 2 ∉ ps) (h3 : 3 ∉ ps) :
    ∃ L, IntervalBound (CondensedTwinGood ps.prod) L := by
  have h3ps := hps.cons_prime Nat.prime_three h3
  have h23ps := h3ps.cons_prime Nat.prime_two (by simp [h2])
  have hb := twin_intervalBound_of_pairedBound (pairedBound_period h23ps)
  simp only [List.prod_cons] at hb
  have heq : 2 * (3 * ps.prod) = 6 * ps.prod := by omega
  rw [heq, twinGood_six_eq_stretch] at hb
  exact ⟨ps.prod, intervalBound_of_stretch (by decide) (-1) hb⟩

/-- Exact twin modulo-six condensation. No unrestricted paired-cover optimum
is substituted for the twin-specific condensed predicate. -/
theorem twinJacobsthal_six {ps : List ℕ} (hps : PrimeSupport ps)
    (h2 : 2 ∉ ps) (h3 : 3 ∉ ps) :
    twinJacobsthal (6 * ps.prod) = 6 * condensedTwinLength ps.prod := by
  unfold twinJacobsthal condensedTwinLength
  rw [twinGood_six_eq_stretch]
  exact intervalLength_stretch (condensedTwin_exists hps h2 h3) (by decide) (-1)

/-- Corollary 2.2(2) with the now-proved per-support covering constant. -/
theorem goldbach_nonvanishing_maxCover {ps : List ℕ} (hps : PrimeSupport ps)
    (h2 : 2 ∉ ps) (h3 : 3 ∉ ps) {N : ℕ} (heven : N % 2 = 0)
    (hN : 6 * maxCover ps + 6 ≤ N) : 0 < goldbachCount ps.prod N := by
  have h3ps := hps.cons_prime Nat.prime_three h3
  have h23ps := h3ps.cons_prime Nat.prime_two (by simp [h2])
  have hex := pairedJacobsthal_exact h23ps.squarefree
  have heq : (2 :: 3 :: ps).prod = 6 * ps.prod := by simp [List.prod_cons]; omega
  rw [heq, pairedJacobsthal_six hps h2 h3] at hex
  exact goldbach_threshold ((coverable_zero ps).lt_period hps) heven hex.1 hN

end TwinJacobsthal

import TwinJacobsthal.Basic

namespace TwinJacobsthal

/-- Integer gcd depends only on the residue modulo the modulus. -/
theorem gcd_eq_of_mod_eq {m : ℕ} {x y : ℤ} (h : x % m = y % m) :
    Int.gcd x m = Int.gcd y m := by
  have hxy : (m : ℤ) ∣ x - y := by
    apply Int.dvd_of_emod_eq_zero
    rw [Int.sub_emod, h, sub_self, Int.zero_emod]
  have step (a b : ℤ) (hab : (m : ℤ) ∣ a - b) : Int.gcd a m ∣ Int.gcd b m := by
    apply Int.natCast_dvd_natCast.mp
    apply Int.dvd_coe_gcd
    · have hd : (Int.gcd a m : ℤ) ∣ a - b := dvd_trans Int.gcd_dvd_right hab
      have hh := Int.dvd_sub (Int.gcd_dvd_left (a := a) (b := (m : ℤ))) hd
      simpa only [sub_sub_cancel] using hh
    · exact Int.gcd_dvd_right
  exact Nat.dvd_antisymm (step x y hxy) (step y x (by
    simpa only [neg_sub] using Int.dvd_neg.mpr hxy))

/-- Congruent integer inputs have the same paired-coprimality status. -/
theorem pairGood_mod {m : ℕ} {a b c d : ℤ}
    (ha : a % m = c % m) (hb : b % m = d % m) :
    PairGood m a b ↔ PairGood m c d := by
  unfold PairGood
  rw [gcd_eq_of_mod_eq ha, gcd_eq_of_mod_eq hb]

/-- Exhaustive finite test over residues modulo 2m. Using 2m retains parity
also when m is odd. The offset i+1 ranges over exactly 1,...,L. -/
def FinitePairedBound (m L : ℕ) : Prop :=
  ∀ a ∈ List.range (2 * m), ∀ b ∈ List.range (2 * m), a % 2 = b % 2 →
    ∃ i ∈ List.range L,
      Nat.gcd (a + (i + 1)) m = 1 ∧ Nat.gcd (b + (i + 1)) m = 1

instance (m L : ℕ) : Decidable (FinitePairedBound m L) :=
  inferInstanceAs (Decidable (∀ a ∈ List.range (2 * m),
    ∀ b ∈ List.range (2 * m), a % 2 = b % 2 →
    ∃ i ∈ List.range L, Nat.gcd (a + (i + 1)) m = 1 ∧ Nat.gcd (b + (i + 1)) m = 1))

/-- The finite criterion proves the full, integer-quantified bound. -/
theorem pairedBound_of_finite {m L : ℕ} (hm : 0 < m) (hL : 0 < L)
    (hf : FinitePairedBound m L) : PairedBound m L := by
  refine ⟨hL, ?_⟩
  intro a b hab
  let ar := (a % (2 * m : ℕ)).toNat
  let br := (b % (2 * m : ℕ)).toNat
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have ha0 : 0 ≤ a % (2 * m : ℕ) := Int.emod_nonneg _ (by push_cast; omega)
  have hb0 : 0 ≤ b % (2 * m : ℕ) := Int.emod_nonneg _ (by push_cast; omega)
  have haLt := Int.emod_lt_of_pos a (show (0 : ℤ) < (2 * m : ℕ) by push_cast; omega)
  have hbLt := Int.emod_lt_of_pos b (show (0 : ℤ) < (2 * m : ℕ) by push_cast; omega)
  have har : (ar : ℤ) = a % (2 * m : ℕ) := Int.toNat_of_nonneg ha0
  have hbr : (br : ℤ) = b % (2 * m : ℕ) := Int.toNat_of_nonneg hb0
  have haIn : ar ∈ List.range (2 * m) := List.mem_range.mpr (by omega)
  have hbIn : br ∈ List.range (2 * m) := List.mem_range.mpr (by omega)
  have ha2 : (ar : ℤ) % 2 = a % 2 := by
    rw [har]
    exact Int.emod_emod_of_dvd _ (by exact ⟨(m : ℤ), by push_cast; ring⟩)
  have hb2 : (br : ℤ) % 2 = b % 2 := by
    rw [hbr]
    exact Int.emod_emod_of_dvd _ (by exact ⟨(m : ℤ), by push_cast; ring⟩)
  have hp : ar % 2 = br % 2 := by exact_mod_cast (ha2.trans (hab.trans hb2.symm))
  obtain ⟨i, hi, hgood⟩ := hf ar haIn br hbIn hp
  refine ⟨i + 1, by omega, by have := List.mem_range.mp hi; omega, ?_⟩
  have ham : (ar : ℤ) % m = a % m := by
    rw [har]
    exact Int.emod_emod_of_dvd _ (by exact ⟨2, by push_cast; ring⟩)
  have hbm : (br : ℤ) % m = b % m := by
    rw [hbr]
    exact Int.emod_emod_of_dvd _ (by exact ⟨2, by push_cast; ring⟩)
  apply (pairGood_mod (m := m) (c := (ar : ℤ) + (i + 1))
    (d := (br : ℤ) + (i + 1)) ?_ ?_).mpr
  · simpa only [PairGood, ← Int.natCast_add, Int.gcd_natCast_natCast] using hgood
  · conv_lhs => rw [Int.add_emod]
    conv_rhs => rw [Int.add_emod]
    rw [ham]
    push_cast
    rfl
  · conv_lhs => rw [Int.add_emod]
    conv_rhs => rw [Int.add_emod]
    rw [hbm]
    push_cast
    rfl

end TwinJacobsthal

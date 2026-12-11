import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Basic.Real.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.FermatSquarefreeWieferichExclusionBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : FermatSquarefreeWieferichExclusionBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fe/fermat-squarefree-wieferich-exclusion-bound/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — All-m Fermat Square-Divisor Prime Floor (Neither 1093 nor 3511 Divides ANY F_m, Lifting Minimum Possible Square Divisor Prime p ≥ C) (`fermat-squarefree-wieferich-exclusion-bound`):
    Prime bound C such that for EVERY m in N and every prime p <= C, p^2 does not divide 2^(2^m) + 1. -/
def FermatSquarefreeWieferichExclusionBound (C : ℝ) : Prop :=
  ∀ (m p : ℕ), Nat.Prime p → (p : ℝ) ≤ C → ¬ ((p ^ 2) ∣ (2 ^ (2 ^ m) + 1))

private theorem fermat_square_reduction (m p : ℕ) (hp : Nat.Prime p)
    (h : p^2 ∣ 2^(2^m)+1) :
    (2^(m+1) ∣ p-1) ∧ (p^2 ∣ 2^(p-1)-1) := by
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsmall : p ∣ 2^(2^m)+1 := (dvd_pow_self p (by decide : 2 ≠ 0)).trans h
  have hcast : (2 : ZMod p)^(2^m) + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using
      (ZMod.natCast_eq_zero_iff _ _).mpr hsmall
  have hp2 : p ≠ 2 := by
    intro he
    subst p
    rw [show (2 : ZMod 2) = 0 from ZMod.natCast_self 2, zero_pow (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)), zero_add] at hcast
    exact one_ne_zero hcast
  have h2nz : (2 : ZMod p) ≠ 0 := by
    intro h2
    rw [h2, zero_pow (pow_ne_zero _ (by decide : (2:ℕ) ≠ 0)), zero_add] at hcast
    exact one_ne_zero hcast
  have hP : (2 : ZMod p)^(2^m) = -1 := eq_neg_of_add_eq_zero_left hcast
  have hn : (2 : ZMod p)^(2^m) ≠ 1 := by
    intro hh
    rw [hP, ZMod.neg_one_eq_one_iff] at hh
    exact hh.elim hp.ne_one hp2
  have hOrd : orderOf (2 : ZMod p) = 2^(m+1) :=
    orderOf_eq_prime_pow hn (by rw [pow_succ (2 : ℕ), pow_mul, hP]; simp)
  have hd := ZMod.orderOf_dvd_card_sub_one h2nz
  rw [hOrd] at hd
  refine ⟨hd, ?_⟩
  have hcast' : (2 : ZMod (p^2))^(2^m) + 1 = 0 := by
    simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using
      (ZMod.natCast_eq_zero_iff _ _).mpr h
  have hP' : (2 : ZMod (p^2))^(2^m) = -1 := eq_neg_of_add_eq_zero_left hcast'
  have hb : (2 : ZMod (p^2))^(2^(m+1)) = 1 := by
    rw [pow_succ (2 : ℕ), pow_mul, hP']
    simp
  have h' : (2 : ZMod (p^2))^(p-1) = 1 := by
    obtain ⟨k,hk⟩ := hd
    rw [hk,pow_mul,hb,one_pow]
  have hm : 1 ≡ 2^(p-1) [MOD p^2] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa only [Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat] using h'.symm
  exact hm.dvd'

private def notWieferich (p : ℕ) : Bool :=
  (Nat.powMod 2 (p-1) (p^2) != 1 % (p^2)) || (p == 1093) || (p == 3511)

private def checkedBlock (base : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => notWieferich (base+k) && checkedBlock base k

private theorem checkedBlock_spec {base n p : ℕ} (h : checkedBlock base n = true)
    (hlo : base ≤ p) (hhi : p < base+n) : notWieferich p = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [checkedBlock, Bool.and_eq_true] at h
    by_cases he : p = base+n
    · exact he ▸ h.1
    · exact ih h.2 (by omega)

set_option maxRecDepth 4096 in
private theorem smallExceptional {p : ℕ} (h₂ : 2 ≤ p) (hp : p ≤ 4000)
    (h : Nat.powMod 2 (p-1) (p^2) = 1 % (p^2)) : p = 1093 ∨ p = 3511 := by
  have hb : notWieferich p = true := by
    by_cases h₁ : p < 1000
    · exact checkedBlock_spec (base := 2) (n := 998) rfl h₂ (by omega)
    by_cases h₂ : p < 2000
    · exact checkedBlock_spec (base := 1000) (n := 1000) rfl (by omega) (by omega)
    by_cases h₃ : p < 3000
    · exact checkedBlock_spec (base := 2000) (n := 1000) rfl (by omega) (by omega)
    · exact checkedBlock_spec (base := 3000) (n := 1001) rfl (by omega) (by omega)
  simpa only [notWieferich, h, bne_self_eq_false, Bool.false_or, Bool.or_eq_true, beq_iff_eq] using hb

private theorem exceptionalNoSquare (m p : ℕ) (hp : p = 1093 ∨ p = 3511)
    (hord : 2^(m+1) ∣ p-1) : ¬ p^2 ∣ 2^(2^m)+1 := by
  intro h
  have hm : m ≤ 1 := by
    by_contra! hh
    have h8 : (8 : ℕ) ∣ p-1 := (pow_dvd_pow 2 (show 3 ≤ m+1 by omega)).trans hord
    rcases hp with rfl | rfl
    · exact (by decide : ¬ (8 : ℕ) ∣ 1093-1) h8
    · exact (by decide : ¬ (8 : ℕ) ∣ 3511-1) h8
  have hh : m = 0 ∨ m = 1 := by omega
  rcases hh with rfl | rfl <;> rcases hp with rfl | rfl <;>
    exact (Nat.not_dvd_of_pos_of_lt (by decide) (by decide)) h

theorem target_bound : FermatSquarefreeWieferichExclusionBound (4000) := by
  intro m p hp hp' h
  have hbound : p ≤ 4000 := by exact_mod_cast hp'
  obtain ⟨hord,hw⟩ := fermat_square_reduction m p hp h
  have hm : 1 ≡ 2^(p-1) [MOD p^2] := Nat.modEq_of_dvd' (Nat.one_le_pow _ 2 (by decide)) hw
  have hpm : Nat.powMod 2 (p-1) (p^2) = 1 % (p^2) := by
    rw [Nat.powMod_def]
    exact hm.symm
  exact exceptionalNoSquare m p (smallExceptional hp.two_le hbound hpm) hord h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

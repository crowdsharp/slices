import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/le/b32-least-quad-nonresidue-elem-sqrt/ (exclude .lake/) -/


namespace SharpBounds

/-- Elementary upper bound `n(p) ≤ C · √p + 1` on the least quadratic non-residue modulo every odd prime `p ≥ 3` (`C = 1` classical). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ p : ℕ, Nat.Prime p → Odd p →
    ∃ a : ℕ, 1 ≤ a ∧ (a : ℝ) ≤ C * Real.sqrt (p : ℝ) + 1 ∧ ¬ IsSquare (a : ZMod p)

theorem target_bound : target_pred (1) := by
  classical
  refine ⟨by norm_num, ?_⟩
  intro p hp ho
  letI : Fact p.Prime := ⟨hp⟩
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    obtain ⟨k,hk⟩ := ho
    omega
  obtain ⟨x,hx⟩ := FiniteField.exists_nonsquare hchar
  have hN : ∃ a : ℕ, ¬ IsSquare (a : ZMod p) := ⟨x.val, by
    rwa [ZMod.natCast_zmod_val]⟩
  let a := Nat.find hN
  have hant : ¬ IsSquare (a : ZMod p) := Nat.find_spec hN
  have haP : a < p := (Nat.find_min' hN (show ¬ IsSquare (x.val : ZMod p) by
    rwa [ZMod.natCast_zmod_val])).trans_lt (ZMod.val_lt x)
  have ha₀ : 0 < a := by
    by_contra h
    have ha : a = 0 := by omega
    exact hant (by rw [ha, Nat.cast_zero]; exact ⟨0, (zero_mul _).symm⟩)
  have ha₁ : 1 < a := by
    by_contra h
    have ha : a = 1 := by omega
    exact hant (by rw [ha, Nat.cast_one]; exact ⟨1, (one_mul _).symm⟩)
  refine ⟨a, ha₀, ?_, hant⟩
  rw [one_mul]
  by_contra h
  have hsqrt : Real.sqrt (p : ℝ) < ((a-1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (show 1 ≤ a by omega), Nat.cast_one]
    linarith
  have hp₂ : p < (a-1)^2 := by
    have hr : (p : ℝ) < (((a-1 : ℕ) : ℝ))^2 := by
      rw [← Real.sq_sqrt (Nat.cast_nonneg p)]
      exact pow_lt_pow_left₀ hsqrt (Real.sqrt_nonneg _) (by decide)
    exact_mod_cast hr
  let q := p/a
  let r := p%a
  have hqr : r + a*q = p := Nat.mod_add_div p a
  have hr : r < a := Nat.mod_lt _ ha₀
  have hr₀ : 0 < r := by
    by_contra hz
    have hd : a ∣ p := Nat.dvd_of_mod_eq_zero (show r = 0 by omega)
    rcases (Nat.dvd_prime hp).1 hd with h | h <;> omega
  have hqa : q+1 < a := by
    by_contra hz
    have hn : a-1 ≤ q := by omega
    have hmul := Nat.mul_le_mul_left a hn
    have hm := Nat.mul_le_mul_right (a-1) (Nat.sub_le a 1)
    rw [pow_two] at hp₂
    omega
  have hs₁ : IsSquare ((q+1 : ℕ) : ZMod p) := by
    by_contra hc
    exact (not_le.mpr hqa) (Nat.find_min' hN hc)
  have hs₂ : IsSquare ((a-r : ℕ) : ZMod p) := by
    by_contra hc
    exact (not_le.mpr (show a-r < a by omega)) (Nat.find_min' hN hc)
  have hqne : ((q+1 : ℕ) : ZMod p) ≠ 0 := by
    intro he
    have hd := (ZMod.natCast_eq_zero_iff (q+1) p).mp he
    have := Nat.le_of_dvd (Nat.succ_pos q) hd
    omega
  have hprod : (a : ZMod p)*((q+1 : ℕ) : ZMod p) = ((a-r : ℕ) : ZMod p) := by
    have he : a*(q+1) = p+(a-r) := by rw [Nat.mul_succ]; omega
    rw [← Nat.cast_mul, he, Nat.cast_add, ZMod.natCast_self, zero_add]
  rw [← hprod] at hs₂
  have hquot := hs₂.div hs₁
  rw [mul_div_cancel_right₀ _ hqne] at hquot
  exact hant hquot

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

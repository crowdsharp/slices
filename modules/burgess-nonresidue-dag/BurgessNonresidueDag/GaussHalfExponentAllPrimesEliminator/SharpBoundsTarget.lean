import BurgessNonresidueDag.Specs
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Basic

open scoped Classical

namespace BurgessNonresidueDag.GaussHalfExponentAllPrimesEliminator


private theorem least_nonresidue_sqrt (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
    ∃ a : ℕ, 0 < a ∧ a < p ∧ ¬ IsSquare (a : ZMod p) ∧ (a : ℝ) ≤ Real.sqrt p + 1 := by
  classical
  let _prime : Fact p.Prime := ⟨hp⟩
  have ho := hp.odd_of_ne_two (by omega)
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
  refine ⟨a, ha₀, haP, hant, ?_⟩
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

theorem gauss_half_exp_burgess_ok : BurgessNonresidueDag.Specs.GaussHalfExponentAllPrimesEliminatorSpec := by

  intro ε hε p hp3 hp
  let _prime : Fact p.Prime := ⟨hp⟩
  obtain ⟨a, ha, hap, han, hbound⟩ := least_nonresidue_sqrt p hp hp3
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 1 ≤ p)
  have hs1 : 1 ≤ Real.sqrt (p : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    simpa using hp1
  have hPow : Real.sqrt (p : ℝ) ≤ (p : ℝ) ^ ε := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hp1 hε
  refine ⟨a, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_, by linarith⟩
  intro hm
  have hs : legendreSym p (a : ℤ) = -1 := (legendreSym.eq_neg_one_iff' p).mpr han
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega : p ≠ 2))
  have he : p / 2 = (p - 1) / 2 := by omega
  have hmZ : (a : ZMod p) ^ ((p - 1) / 2) = 1 := by
    have hh := congrArg (fun n : ℕ => (n : ZMod p)) hm
    simpa only [ZMod.natCast_mod, Nat.cast_pow, Nat.cast_one] using hh
  have hLeg := legendreSym.eq_pow (p := p) (a : ℤ)
  rw [hs, he] at hLeg
  have bad : (-1 : ZMod p) = 1 := by simpa [hmZ] using hLeg
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
  have hv := congrArg (fun x : ZMod q.succ => x.val) bad
  change (-1 : ZMod q.succ).val = (1 : ZMod q.succ).val at hv
  have hq2 : 2 ≤ q := Nat.le_of_succ_le_succ hp3
  have hq1 : 1 < q.succ := Nat.lt_of_lt_of_le (by decide : 1 < 3) hp3
  rw [ZMod.val_neg_one q, ZMod.val_one_eq_one_mod q.succ, Nat.mod_eq_of_lt hq1] at hv
  omega


end BurgessNonresidueDag.GaussHalfExponentAllPrimesEliminator

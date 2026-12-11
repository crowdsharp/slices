import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factors
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Maximal Consecutive P₂ Almost-Prime Gap max_{2≤a<b≤1000} (b − a) ≤ C (`max_{2 <= a < b <= 1000 consec P_2 numbers} (b - a) <= C  (sharp max = 6 at 871 -> 877)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b : ℕ, 2 ≤ a ∧ a < b ∧ b ≤ 1000 ∧ (Nat.Prime a ∨ ∃ p ∈ Finset.Icc 2 a, ∃ q ∈ Finset.Icc p a, Nat.Prime p ∧ Nat.Prime q ∧ p * q = a) ∧ (Nat.Prime b ∨ ∃ p ∈ Finset.Icc 2 b, ∃ q ∈ Finset.Icc p b, Nat.Prime p ∧ Nat.Prime q ∧ p * q = b) ∧ (∀ m : ℕ, a < m ∧ m < b → ¬ (Nat.Prime m ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, Nat.Prime p ∧ Nat.Prime q ∧ p * q = m)) → ((b : ℝ) - (a : ℝ)) ≤ C

end SharpBounds

namespace SharpBounds
private def smallFactorial : ℕ := 263130836933693530167218012160000000
set_option maxRecDepth 4096 in
private theorem smallFactorial_value : (32 : ℕ).factorial = smallFactorial := by decide +kernel

-- The finite certificate uses fast coprimality tests for 32 < n < 33².
private def primeTest (n : ℕ) : Bool :=
  if 32 < n ∧ n < 1089 then decide (n.Coprime smallFactorial)
  else decide (2 ≤ n ∧ n.minFac = n)

private theorem prime_correct (n : ℕ) : primeTest n = true ↔ Nat.Prime n := by
  by_cases hb : 32 < n ∧ n < 1089
  · rw [primeTest, ite_eq_left hb, decide_eq_true_eq, ← smallFactorial_value,
      Nat.coprime_factorial_iff (by omega : n ≠ 1)]
    constructor
    · intro h
      by_contra hnp
      have hs := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      nlinarith only [hs, hb.2, Nat.mul_self_le_mul_self (show 33 ≤ n.minFac by omega)]
    · intro hp
      simpa only [hp.minFac_eq] using hb.1
  · simp only [primeTest, ite_eq_right hb, decide_eq_true_eq, Nat.prime_def_minFac]

private def p2Test (m : ℕ) : Bool :=
  primeTest m || (primeTest m.minFac && primeTest (m / m.minFac))

private def p2 (m : ℕ) : Prop :=
  m.Prime ∨ ∃ p ∈ Finset.Icc 2 m, ∃ q ∈ Finset.Icc p m, p.Prime ∧ q.Prime ∧ p * q = m

private theorem p2_sound (m : ℕ) (h : p2Test m = true) : p2 m := by
  simp only [p2Test, Bool.or_eq_true, Bool.and_eq_true, prime_correct] at h
  rcases h with hp | ⟨hp, hq⟩
  · exact Or.inl hp
  · have hdiv := Nat.minFac_dvd m
    have hm := Nat.mul_div_cancel' hdiv
    have hmpos : 0 < m := hm ▸ Nat.mul_pos hp.pos hq.pos
    have hqdiv : m / m.minFac ∣ m := ⟨m.minFac, by rw [Nat.mul_comm]; exact hm.symm⟩
    exact Or.inr ⟨m.minFac, Finset.mem_Icc.mpr ⟨hp.two_le, Nat.le_of_dvd hmpos hdiv⟩,
      m / m.minFac, Finset.mem_Icc.mpr ⟨Nat.minFac_le_of_dvd hq.two_le hqdiv, Nat.le_of_dvd hmpos hqdiv⟩,
      hp, hq, hm⟩

private def gapOK (a : ℕ) : Bool := (List.range' (a + 1) 6).any p2Test

set_option maxRecDepth 8192 in
private theorem gapsOK : (List.range' 2 992).all gapOK = true := by decide +kernel

private theorem haveGapWitness (a : ℕ) (hl : 2 ≤ a) (hu : a ≤ 993) :
    ∃ m : ℕ, a < m ∧ m ≤ a + 6 ∧ p2 m := by
  have ha : a ∈ List.range' 2 992 := List.mem_range'.mpr ⟨a - 2, by omega, by omega⟩
  obtain ⟨m, hm, h⟩ := List.any_eq_true.mp (List.all_eq_true.mp gapsOK a ha)
  obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hm
  exact ⟨_, by omega, by omega, p2_sound _ h⟩

theorem target_bound : target_pred (6 : ℝ) := by
  intro a b h
  by_contra! hab
  have hR : (a : ℝ)+6 < (b : ℝ) := by linarith
  have hN : a+6 < b := by exact_mod_cast hR
  obtain ⟨m,hma,hmb,hm⟩ := haveGapWitness a h.1 (by have := h.2.2.1; omega)
  exact h.2.2.2.2.2 m ⟨hma, by omega⟩ hm
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

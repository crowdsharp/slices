import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fin.VecNotation
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

namespace SharpBounds

/-- Odd 3-Prime Strong-Giuga Harmonic Deficit min_{3≤p<q<r} (1 − (1/p + 1/q + 1/r − 1/(pqr))) ≥ C (`min_{3 <= p < q < r odd primes} (1 - (1/p + 1/q + 1/r - 1/(p*q*r))) >= C  (12 / 35 = 0.342857... at 3*5*7 = 105)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p q r : ℕ, 3 ≤ p ∧ p < q ∧ q < r ∧ Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r → C ≤ (1 : ℝ) - ((1 : ℝ) / (p : ℝ) + 1 / (q : ℝ) + 1 / (r : ℝ) - 1 / ((p * q * r : ℕ) : ℝ))

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1/3 : ℝ) := by
  rintro p q r ⟨hp,hpq,hqr,hP,hQ,hR⟩
  have hq : 5 ≤ q := by
    by_contra! h
    exact (by decide : ¬Nat.Prime 4) (by simpa only [show q = 4 by omega] using hQ)
  have hr : 7 ≤ r := by
    by_contra! h
    exact (by decide : ¬Nat.Prime 6) (by simpa only [show r = 6 by omega] using hR)
  let a := (1:ℝ)/(p:ℝ)
  let b := (1:ℝ)/(q:ℝ)
  let c := (1:ℝ)/(r:ℝ)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have ha' : a ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp)
  have hb' : b ≤ 1/5 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hq)
  have hc' : c ≤ 1/7 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr)
  have hprod : (1:ℝ)/((p*q*r:ℕ):ℝ) = a*b*c := by
    simp [a,b,c,Nat.cast_mul,one_div,mul_inv_rev,mul_comm,mul_left_comm,mul_assoc]
  rw [hprod]
  change (1/3:ℝ) ≤ 1-(a+b+c-a*b*c)
  calc
    _ = 1-((1/3:ℝ)+1/5+1/7-(1/3:ℝ)*(1/5)*(1/7)) := by norm_num
    _ ≤ 1-(a+1/5+1/7-a*(1/5)*(1/7)) := by linarith only [ha']
    _ ≤ 1-(a+b+1/7-a*b*(1/7)) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hb') (show 0 ≤ 1-a*(1/7) by linarith only [ha'])]
    _ ≤ 1-(a+b+c-a*b*c) := by
      have hm : a*b ≤ (1/3:ℝ)*(1/5) := mul_le_mul ha' hb' hb (by norm_num)
      have hpos : 0 ≤ 1-a*b := by linarith only [hm]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hc') hpos]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

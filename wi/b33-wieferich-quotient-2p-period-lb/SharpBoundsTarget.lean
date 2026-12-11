import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Minimum Multiplicative Order of 2 Modulo Any Odd Prime Square p² of a Non-Wieferich Prime (`orderOf (2 : ZMod (p^2)) >= C * orderOf (2 : ZMod p)  for non-Wieferich odd prime p`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (p : ℕ), p.Prime → 3 ≤ p → ¬ ((p ^ 2) ∣ (2 ^ (p - 1) - 1)) → C * (orderOf (2 : ZMod p) : ℝ) ≤ (orderOf (2 : ZMod (p ^ 2)) : ℝ)

end SharpBounds

namespace SharpBounds
private theorem squareZeroPow {R : Type*} [CommRing R] (a b : R) (hb : b^2 = 0) (n : ℕ) :
    (a+b)^(n+1) = a^(n+1)+((n:R)+1) * a^n*b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (a+b), ih, pow_succ a (n+1), pow_succ a n]
    simp only [Nat.cast_succ]
    linear_combination ((n:R)+1)*a^n*hb

private theorem natPowRoot (p x e : ℕ) (hx : 1 ≤ x)
    (h : p^2 ∣ x^e-1) : (x : ZMod (p^2))^e = 1 := by
  have hh : 1 ≤ x^e := Nat.pow_pos (by omega)
  have hc := Nat.modEq_of_dvd' hh h
  have hz := (ZMod.natCast_eq_natCast_iff 1 (x^e) (p^2)).2 hc
  exact (by simpa only [Nat.cast_one,Nat.cast_pow] using hz.symm)

private theorem powRootDvd (p x e : ℕ) (hx : 1 ≤ x)
    (h : (x : ZMod (p^2))^e = 1) : p^2 ∣ x^e-1 := by
  have hh : 1 ≤ x^e := Nat.pow_pos (by omega)
  apply (Nat.modEq_iff_dvd' hh).1
  exact (ZMod.natCast_eq_natCast_iff _ _ _).1 (by simpa only [Nat.cast_one,Nat.cast_pow] using h.symm)

private theorem pSquareZero (p k : ℕ) : (((p*k : ℕ) : ZMod (p^2)))^2 = 0 := by
  rw [Nat.cast_mul, mul_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]


theorem target_bound : target_pred (3 : ℝ) := by
  intro p hp hp3 hn
  letI : Fact p.Prime := ⟨hp⟩
  letI : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let d := orderOf (2 : ZMod p)
  let D := orderOf (2 : ZMod (p^2))
  have hpd : ¬ p ∣ 2 := fun h => by have hh := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  have hu : IsUnit (2 : ZMod (p^2)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide : 0 < 2)).2 hpd
  have hD : 0 < D := hu.isOfFinOrder.orderOf_pos
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    exact hpd ((ZMod.natCast_eq_zero_iff 2 p).1 h)
  have hd : d ∣ p-1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2)
  let z := ZMod.castHom (show p ∣ p^2 by rw [pow_two]; exact dvd_mul_right _ _) (ZMod p)
  have hs : d ∣ D := by
    apply orderOf_dvd_of_pow_eq_one
    have h := congrArg z (pow_orderOf_eq_one (2 : ZMod (p^2)))
    simpa only [map_pow,map_ofNat,map_one] using h
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hs hD
  have hcong : 1 ≡ (2 : ℕ)^d [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff 1 ((2 : ℕ)^d) p).1
    rw [Nat.cast_one,Nat.cast_pow]
    exact (pow_orderOf_eq_one (2 : ZMod p)).symm
  have hdy : 1 ≤ (2 : ℕ)^d := Nat.pow_pos (by decide)
  obtain ⟨k,hk⟩ := (Nat.modEq_iff_dvd' hdy).1 hcong
  have hk' : (2 : ℕ)^d = 1 + p*k := by omega
  have hlift : (2 : ZMod (p^2))^(d*p) = 1 := by
    have he : (2 : ZMod (p^2))^d = 1 + ((p*k : ℕ) : ZMod (p^2)) := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one] using
        congrArg (fun n : ℕ => (n : ZMod (p^2))) hk'
    rw [pow_mul,he]
    have hs : (p-1)+1 = p := by omega
    calc
      _ = (1 + ((p*k : ℕ) : ZMod (p^2)))^((p-1)+1) :=
        congrArg (fun n : ℕ => (1 + ((p*k : ℕ) : ZMod (p^2)))^n) hs.symm
      _ = 1 := by
        rw [squareZeroPow 1 _ (pSquareZero p k)]
        have hpk : (((p-1 : ℕ) : ZMod (p^2)) + 1) = (p : ZMod (p^2)) := by
          simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun n : ℕ => (n : ZMod (p^2))) hs
        rw [hpk, one_pow, one_pow, mul_one, Nat.cast_mul, ← mul_assoc,
          ← pow_two, ← Nat.cast_pow, ZMod.natCast_self, zero_mul, add_zero]
  have hDdvd : D ∣ d*p := orderOf_dvd_of_pow_eq_one hlift
  obtain ⟨j,hj⟩ := hs
  have hjdvd : j ∣ p := by
    apply Nat.dvd_of_mul_dvd_mul_left hdpos
    rwa [← hj]
  have hjp : j = p := by
    rcases hp.eq_one_or_self_of_dvd j hjdvd with h1 | h1
    · exfalso
      have hDd : D = d := by simpa [h1] using hj
      have hdv : D ∣ p-1 := hDd ▸ hd
      exact hn (powRootDvd p 2 (p-1) (by decide) ((orderOf_dvd_iff_pow_eq_one).1 hdv))
    · exact h1
  rw [hjp] at hj
  change (3 : ℝ)*(d : ℝ) ≤ (D : ℝ)
  rw [hj]
  rw [Nat.cast_mul,mul_comm (d:ℝ) (p:ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hp3) (Nat.cast_nonneg _)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

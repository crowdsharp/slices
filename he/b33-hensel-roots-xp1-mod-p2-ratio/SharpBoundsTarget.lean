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

open Classical

namespace SharpBounds

/-- Hensel Lift Root-Count Ratio #{x ≤ p² : x^{p−1} ≡ 1 (mod p²)} / (p − 1) ≤ C (`#{1 <= x <= p^2 : p^2 | (x^(p-1) - 1)} <= C * (p - 1)  (all odd primes p)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (p : ℕ), p.Prime → 3 ≤ p → (((Finset.Icc 1 (p ^ 2)).filter (fun x => (p ^ 2) ∣ (x ^ (p - 1) - 1))).card : ℝ) ≤ C * ((p : ℝ) - 1)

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


private theorem injectionStep (p x y : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p)
    (hx : 1 ≤ x) (hx' : x ≤ p^2) (hy : 1 ≤ y) (hxy : y ≤ x)
    (hxroot : p^2 ∣ x^(p-1)-1) (hyroot : p^2 ∣ y^(p-1)-1)
    (hmod : x % p = y % p) : x = y := by
  have hd : p ∣ x-y := (Nat.modEq_iff_dvd' hxy).1 hmod.symm
  obtain ⟨k,hk⟩ := hd
  have hxy' : x = y+p*k := by omega
  have hxR := natPowRoot p x (p-1) hx hxroot
  have hyR := natPowRoot p y (p-1) hy hyroot
  have hxyR : (x : ZMod (p^2))=(y : ZMod (p^2)) + ((p*k : ℕ) : ZMod (p^2)) := by
    simpa only [Nat.cast_add] using congrArg (fun n : ℕ => (n : ZMod (p^2))) hxy'
  rw [hxyR,show p-1=(p-2)+1 by omega,squareZeroPow _ _ (pSquareZero p k)] at hxR
  rw [show (p-2)+1=p-1 by omega,hyR] at hxR
  have hp₀ : 0 < p := hp.pos
  have hz : (((p-1)*y^(p-2)*(p*k) : ℕ) : ZMod (p^2)) = 0 := by
    push_cast
    have hh : (((p-2 : ℕ) : ZMod (p^2))+1) = ((p-1 : ℕ) : ZMod (p^2)) := by
      rw [← Nat.cast_one,← Nat.cast_add,show p-2+1=p-1 by omega]
    rw [← hh]
    exact add_left_cancel (show (1 : ZMod (p^2)) + _ = 1 + 0 by simpa only [add_zero,Nat.cast_mul] using hxR)
  have hpd := (ZMod.natCast_eq_zero_iff _ _).1 hz
  have hpD : p ∣ ((p-1)*y^(p-2))*k := by
    apply Nat.dvd_of_mul_dvd_mul_left hp₀
    simpa only [pow_two, Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using hpd
  have hyr : ¬ p ∣ y := by
    intro h
    have hm := dvd_trans (show p ∣ p^2 by rw [pow_two]; exact dvd_mul_right _ _) hyroot
    have hyexp : p ∣ y^(p-1) := dvd_pow h (by omega : p-1 ≠ 0)
    have h1 : 1 ≤ y^(p-1) := Nat.pow_pos (by omega)
    have hd := Nat.dvd_sub hyexp hm
    rw [Nat.sub_sub_self h1] at hd
    exact hp.not_dvd_one hd
  have hpn : ¬ p ∣ p-1 := by
    intro h
    have hl := Nat.le_of_dvd (by omega : 0 < p-1) h
    omega
  have hpk : p ∣ k := by
    rcases hp.dvd_mul.mp hpD with h | h
    · rcases hp.dvd_mul.mp h with h | h
      · exact (hpn h).elim
      · exact (hyr (hp.dvd_of_dvd_pow h)).elim
    · exact h
  have hw : p^2 ∣ x-y := by
    rw [hk,pow_two]
    exact Nat.mul_dvd_mul_left p hpk
  have hh : x-y < p^2 := by omega
  have hzero := Nat.eq_zero_of_dvd_of_lt hw hh
  omega

theorem target_bound : target_pred (1 : ℝ) := by
  intro p hp hp3
  let S := (Finset.Icc 1 (p^2)).filter (fun x => (p^2) ∣ (x ^ (p-1)-1))
  have h : S.card ≤ (Finset.Icc 1 (p-1)).card := by
    apply Finset.card_le_card_of_injOn (fun x => x%p)
    · intro x hx
      obtain ⟨hmem,hroot⟩ := Finset.mem_filter.mp hx
      have hx1 := (Finset.mem_Icc.mp hmem).1
      have hn : x%p ≠ 0 := by
        intro h
        have hpd := Nat.dvd_iff_mod_eq_zero.mpr h
        have hxp : p ∣ x^(p-1) := dvd_pow hpd (by omega : p-1 ≠ 0)
        have h1 : 1 ≤ x^(p-1) := Nat.pow_pos (by omega)
        have hm := dvd_trans (show p ∣ p^2 by rw [pow_two]; exact dvd_mul_right _ _) hroot
        have h' := Nat.dvd_sub hxp hm
        rw [Nat.sub_sub_self h1] at h'
        exact hp.not_dvd_one h'
      have hm := Nat.mod_lt x hp.pos
      change x%p ∈ Finset.Icc 1 (p-1)
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
    · intro x hx y hy hxy
      obtain ⟨hxm,hxr⟩ := Finset.mem_filter.mp hx
      obtain ⟨hym,hyr⟩ := Finset.mem_filter.mp hy
      obtain ⟨hx₀,hx₁⟩ := Finset.mem_Icc.mp hxm
      obtain ⟨hy₀,hy₁⟩ := Finset.mem_Icc.mp hym
      rcases le_total y x with hh|hh
      · exact injectionStep p x y hp hp3 hx₀ hx₁ hy₀ hh hxr hyr hxy
      · exact (injectionStep p y x hp hp3 hy₀ hy₁ hx₀ hh hyr hxr hxy.symm).symm
  have hc : (Finset.Icc 1 (p-1)).card = p-1 := by rw [Nat.card_Icc]; omega
  rw [hc] at h
  change (↑S.card : ℝ) ≤ 1 * ((p : ℝ)-1)
  have hr : ((p-1 : ℕ) : ℝ) = (p:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  rw [one_mul, ← hr]
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

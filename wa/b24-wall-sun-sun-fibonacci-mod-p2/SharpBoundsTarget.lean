import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Airtight Mathlib-bound spec: universal Fibonacci law underlying Wall–Sun–Sun primes —
    for every prime `p ≠ 2, 5`, `p ∣ Nat.fib (p - 1)` or `p ∣ Nat.fib (p + 1)` (`C = 1`). -/
def B24WallSunSunFibonacciModP2Bound (C : ℝ) : Prop :=
  C = 1 ∧ ∀ p : ℕ, p.Prime → p ≠ 2 → p ≠ 5 →
    p ∣ Nat.fib (p - 1) ∨ p ∣ Nat.fib (p + 1)

end SharpBounds

namespace SharpBounds
private theorem binetDifference {F : Type*} [CommRing F] (a b : F)
    (ha : a^2=a+1) (hb : b^2=b+1) (n : ℕ) :
    (Nat.fib n : F)*(a-b) = a^n-b^n := by
  have h (k : ℕ) : ((Nat.fib k : F)*(a-b) = a^k-b^k) ∧
      ((Nat.fib (k+1) : F)*(a-b) = a^(k+1)-b^(k+1)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      refine ⟨ih.2,?_⟩
      change (Nat.fib (k+2):F)*(a-b)= a^(k+2)-b^(k+2)
      rw [Nat.fib_add_two, Nat.cast_add, add_mul, ih.1, ih.2, pow_add a k 2, pow_add b k 2,
          pow_succ a k, pow_succ b k,ha,hb]
      ring
  exact (h n).1

theorem target_bound : B24WallSunSunFibonacciModP2Bound (1 : ℝ) := by
  refine ⟨rfl,?_⟩
  intro p hp hp2 hp5
  letI : Fact p.Prime := ⟨hp⟩
  let F := AlgebraicClosure (ZMod p)
  letI : CharP F p := charP_of_injective_algebraMap' (A := F) (ZMod p) p
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (5 : F) (by decide : 0 < 2)
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (CharP.cast_eq_zero_iff F p 2).1 h
    rcases (show Nat.Prime 2 by norm_num).eq_one_or_self_of_dvd p hd with h1 | h1
    · exact hp.ne_one h1
    · exact hp2 h1
  have h5 : (5 : F) ≠ 0 := by
    intro h
    have hd : p ∣ 5 := (CharP.cast_eq_zero_iff F p 5).1 h
    rcases (show Nat.Prime 5 by norm_num).eq_one_or_self_of_dvd p hd with h1 | h1
    · exact hp.ne_one h1
    · exact hp5 h1
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hs
    exact h5 hs.symm
  have he (n : ℕ) : ((n : F)^p) = (n : F) := by
    have h := congrArg (algebraMap (ZMod p) F) (ZMod.pow_card (n : ZMod p))
    simpa only [map_pow,map_natCast] using h
  have hs' : (s^p)^2 = s^2 := by
    rw [← pow_mul, Nat.mul_comm p 2, pow_mul, hs]
    exact he 5
  have hsdec : s^p=s ∨ s^p = -s := by
    have h : (s^p-s)*(s^p+s)=0 := by linear_combination hs'
    rcases mul_eq_zero.mp h with h|h
    · exact Or.inl (sub_eq_zero.mp h)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h)
  let a := (1+s)/2
  let b := (1-s)/2
  have hab : a-b=s := by
    dsimp [a,b]
    field_simp
    ring
  have ha : a^2=a+1 := by
    dsimp [a]
    field_simp
    linear_combination hs
  have hb : b^2=b+1 := by
    dsimp [b]
    field_simp
    linear_combination hs
  have hab' : a*b = -1 := by
    dsimp [a,b]
    field_simp
    linear_combination -hs
  have ha0 : a ≠ 0 := by
    intro h
    rw [h,zero_mul] at hab'
    exact (neg_ne_zero.mpr one_ne_zero) hab'.symm
  have hb0 : b ≠ 0 := by
    intro h
    rw [h,mul_zero] at hab'
    exact (neg_ne_zero.mpr one_ne_zero) hab'.symm
  have hF (n : ℕ) (hn : a^n=b^n) : p ∣ Nat.fib n := by
    have h := binetDifference a b ha hb n
    rw [hn,sub_self,hab] at h
    exact (CharP.cast_eq_zero_iff F p _).1 ((mul_eq_zero.mp h).resolve_right hs0)
  have hpa : a^p=(1+s^p)/2 := by
    dsimp [a]
    rw [div_pow, add_pow_char (1 : F) s p, one_pow, (show (2 : F)^p = 2 from he 2)]
  have hpb : b^p=(1-s^p)/2 := by
    dsimp [b]
    rw [div_pow, sub_pow_char (p := p) (1 : F) s, one_pow, (show (2 : F)^p = 2 from he 2)]
  rcases hsdec with hpS|hpS
  · left
    rw [hpS] at hpa hpb
    have hsuc : (p-1)+1=p := by have := hp.pos; omega
    have hpA : a^(p-1)=1 := by
      apply mul_right_cancel₀ ha0
      rw [← pow_succ, hsuc, hpa,one_mul]
    have hpB : b^(p-1)=1 := by
      apply mul_right_cancel₀ hb0
      rw [← pow_succ, hsuc, hpb,one_mul]
    exact hF (p-1) (hpA.trans hpB.symm)
  · right
    rw [hpS] at hpa hpb
    have hpA : a^p=b := by simpa only [sub_eq_add_neg,b] using hpa
    have hpB : b^p=a := by simpa only [sub_neg_eq_add,a] using hpb
    apply hF
    rw [pow_succ a,pow_succ b,hpA,hpB,mul_comm a b]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

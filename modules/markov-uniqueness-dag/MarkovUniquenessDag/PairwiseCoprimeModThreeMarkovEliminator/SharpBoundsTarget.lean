import MarkovUniquenessDag.Specs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace MarkovUniquenessDag.PairwiseCoprimeModThreeMarkovEliminator

private lemma repeat_classify (a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (h : a^2+a^2+b^2 = 3*a*a*b) : a=1 ∧ (b=1 ∨ b=2) := by
  have hLeft : a^2 ∣ a^2 + a^2 := Nat.dvd_add dvd_rfl dvd_rfl
  have hRight : a^2 ∣ 3*a*a*b := by
    refine ⟨3*b, ?_⟩
    ring
  have hpow : a^2 ∣ b^2 := (Nat.dvd_add_iff_right hLeft).mpr (h ▸ hRight)
  obtain ⟨s,hs⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hpow
  have hspos : 0 < s := by
    by_contra! h0
    have hz : s=0 := by omega
    rw [hz,mul_zero] at hs
    omega
  have he : 2+s^2 = 3*a*s := by
    apply Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (n := 2) ha)
    calc
      a^2*(2+s^2) = a^2+a^2+(a*s)^2 := by ring
      _ = 3*a*a*(a*s) := by rwa [← hs]
      _ = a^2*(3*a*s) := by ring
  have hs2 : s ∣ 2 := (Nat.dvd_add_iff_left (show s ∣ s^2 from ⟨s,by ring⟩)).mpr
    (he.symm ▸ Nat.dvd_mul_left s (3*a))
  rcases (Nat.dvd_prime Nat.prime_two).mp hs2 with rfl | rfl
  · exact ⟨by omega,Or.inl (by omega)⟩
  · exact ⟨by omega,Or.inr (by omega)⟩

private lemma descend (x y z : ℕ) (hx : 1 ≤ x) (hxy : x ≤ y) (hyz : y < z)
    (he : x^2+y^2+z^2 = 3*x*y*z) :
    ∃ w : ℕ, 1 ≤ w ∧ w ≤ y ∧ z+w = 3*x*y ∧
      x^2+y^2+w^2 = 3*x*y*w := by
  have hx' : (0 : ℤ) < (x : ℤ) := by exact_mod_cast (by omega : 0 < x)
  have hxy' : (x : ℤ) ≤ (y : ℤ) := by exact_mod_cast hxy
  have hyz' : (y : ℤ) < (z : ℤ) := by exact_mod_cast hyz
  have hz' : (0 : ℤ) < (z : ℤ) := by exact_mod_cast (by omega : 0 < z)
  have hZ : (x : ℤ)^2 + (y : ℤ)^2 + (z : ℤ)^2 = 3*(x : ℤ)*(y : ℤ)*(z : ℤ) := by
    exact_mod_cast he
  let v : ℤ := 3*(x : ℤ)*(y : ℤ) - (z : ℤ)
  have hvProd : v*(z : ℤ) = (x : ℤ)^2 + (y : ℤ)^2 := by
    dsimp [v]
    linear_combination -hZ
  have hv : 0 < v := (mul_pos_iff_of_pos_right hz').mp (by rw [hvProd]; positivity)
  have hQuad : (y - (z : ℤ)) * (y - v) = (x : ℤ)^2 + 2*(y : ℤ)^2 - 3*x*(y : ℤ)^2 := by
    dsimp [v]
    linear_combination -hZ
  have hx2 : (x : ℤ)^2 ≤ (y : ℤ)^2 := pow_le_pow_left₀ (by omega) hxy' 2
  have hProd := mul_le_mul_of_nonneg_right (by omega : 3 ≤ 3*(x : ℤ)) (sq_nonneg (y : ℤ))
  have hvY : v ≤ (y : ℤ) := by
    by_contra! h
    have hpos : 0 < (y - (z : ℤ)) * (y-v) :=
      mul_pos_of_neg_of_neg (by omega) (by omega)
    nlinarith only [hpos,hQuad,hx2,hProd]
  let w := v.toNat
  have hw : (w : ℤ) = v := Int.toNat_of_nonneg hv.le
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · exact_mod_cast (show (1 : ℤ) ≤ (w : ℤ) by omega)
  · exact_mod_cast (show (w : ℤ) ≤ (y : ℤ) by simpa only [hw] using hvY)
  · exact_mod_cast (show (z : ℤ) + (w : ℤ) = 3*(x : ℤ)*(y : ℤ) by rw [hw]; dsimp [v]; ring)
  · have hNew : (x : ℤ)^2 + (y : ℤ)^2 + v^2 = 3*(x : ℤ)*(y : ℤ)*v := by
      dsimp [v]
      linear_combination hZ
    rw [← hw] at hNew
    exact_mod_cast hNew

private lemma coprime_of_complement (x w z k : ℕ) (h : z+w = x*k)
    (hw : Nat.Coprime x w) : Nat.Coprime x z := by
  let g := x.gcd z
  have hgx : g ∣ x := Nat.gcd_dvd_left _ _
  have hgz : g ∣ z := Nat.gcd_dvd_right _ _
  have hgw : g ∣ w := (Nat.dvd_add_iff_right hgz).mpr (h ▸ Nat.dvd_mul_right_of_dvd hgx k)
  have hOne : g ∣ 1 := hw.gcd_eq_one ▸ Nat.dvd_gcd hgx hgw
  exact Nat.dvd_one.mp hOne

theorem pairwise_coprime_mod3_markov_ok : MarkovUniquenessDag.Specs.PairwiseCoprimeModThreeMarkovEliminatorSpec := by

  intro x y z h
  induction z using Nat.strongRecOn generalizing x y with
  | ind z ih =>
    rcases h with ⟨hx,hxy,hyz,he⟩
    by_cases hz1 : z=1
    · have hx1 : x=1 := by omega
      have hy1 : y=1 := by omega
      subst x
      subst y
      subst z
      decide
    have hylt : y < z := by
      by_contra! hbad
      have heq : y=z := by omega
      subst z
      have hR : y^2+y^2+x^2 = 3*y*y*x := by
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_assoc,Nat.mul_comm,
          Nat.mul_left_comm] using he
      exact hz1 (repeat_classify y x (by omega) hx hR).1
    obtain ⟨w,hw,hwy,hzSum,hNew⟩ := descend x y z hx hxy hylt he
    have parent : Nat.Coprime x y ∧ Nat.Coprime x w ∧ Nat.Coprime y w ∧
        x % 3 ≠ 0 ∧ y % 3 ≠ 0 ∧ w % 3 ≠ 0 := by
      by_cases hwx : w ≤ x
      · have hParent : Specs.IsOrderedMarkovTriple w x y :=
          ⟨hw,hwx,hxy,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_assoc,
            Nat.mul_comm,Nat.mul_left_comm] using hNew⟩
        obtain ⟨hwx',hwy',hxy',hw3,hx3,hy3⟩ := ih y hylt w x hParent
        exact ⟨hxy',hwx'.symm,hwy'.symm,hx3,hy3,hw3⟩
      · have hParent : Specs.IsOrderedMarkovTriple x w y :=
          ⟨hx,by omega,hwy,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_assoc,
            Nat.mul_comm,Nat.mul_left_comm] using hNew⟩
        obtain ⟨hxw,hxy',hwy',hx3,hw3,hy3⟩ := ih y hylt x w hParent
        exact ⟨hxy',hxw,hwy'.symm,hx3,hy3,hw3⟩
    obtain ⟨hxy',hxw,hyw,hx3,hy3,hw3⟩ := parent
    have hxMul : z+w = x*(3*y) := hzSum.trans (by ring)
    have hyMul : z+w = y*(3*x) := hzSum.trans (by ring)
    have hz3 : z % 3 ≠ 0 := by
      have hMod : z+w = 3*(x*y) := hzSum.trans (by ring)
      omega
    exact ⟨hxy',coprime_of_complement x w z _ hxMul hxw,
      coprime_of_complement y w z _ hyMul hyw,hx3,hy3,hz3⟩


end MarkovUniquenessDag.PairwiseCoprimeModThreeMarkovEliminator

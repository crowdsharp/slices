import MarkovUniquenessDag.Specs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace MarkovUniquenessDag.SingularMarkovOneTwoEliminator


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

theorem singular_markov_1_2_ok : MarkovUniquenessDag.Specs.SingularMarkovOneTwoEliminatorSpec := by

  intro x y z h
  rcases h with ⟨hx,hxy,hyz,he⟩
  have smallOne (hz : z = 1) : x = 1 ∧ y = 1 := by omega
  have smallTwo (hz : z = 2) : x = 1 ∧ y = 1 := by
    subst z
    have hx2 : x ≤ 2 := hxy.trans hyz
    have hy1 : 1 ≤ y := hx.trans hxy
    interval_cases x <;> interval_cases y <;> first | exact ⟨rfl,rfl⟩ | exact ((by decide : ¬ _) he).elim
  refine ⟨⟨?_,?_⟩, smallOne, smallTwo⟩
  · rintro (hxy' | hyz')
    · subst y
      exact (repeat_classify x z hx (by omega) (by simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using he)).2
    · subst z
      have hRe : y^2 + y^2 + x^2 = 3*y*y*x := by
        simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using he
      exact Or.inl (repeat_classify y x (by omega) hx hRe).1
  · rintro (h | h)
    · exact Or.inl ((smallOne h).1.trans (smallOne h).2.symm)
    · exact Or.inl ((smallTwo h).1.trans (smallTwo h).2.symm)


end MarkovUniquenessDag.SingularMarkovOneTwoEliminator

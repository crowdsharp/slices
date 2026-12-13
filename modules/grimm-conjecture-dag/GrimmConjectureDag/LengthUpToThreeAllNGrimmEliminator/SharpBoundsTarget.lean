import GrimmConjectureDag.Specs
import Mathlib.Tactic.FinCases

namespace GrimmConjectureDag.LengthUpToThreeAllNGrimmEliminator

open Specs

private theorem prime_factor {m : ℕ} (hm : 2 ≤ m) :
    ∃ p, p.Prime ∧ p ∣ m :=
  ⟨m.minFac, Nat.minFac_prime (by omega), Nat.minFac_dvd _⟩

private theorem odd_prime_factor {m : ℕ} (hm : 2 ≤ m) (hn : ¬ m.Prime)
    (h4 : m % 4 = 2) : ∃ p, p.Prime ∧ p ∣ m ∧ p ≠ 2 := by
  have hm2 : m ≠ 2 := fun h => hn (h ▸ Nat.prime_two)
  obtain ⟨p, hp, hpm⟩ := prime_factor (m := m / 2) (by omega)
  have hpd : p ∣ m := by
    have he : m = 2 * (m / 2) := by omega
    conv_rhs => rw [he]
    exact hpm.mul_left 2
  refine ⟨p, hp, hpd, ?_⟩
  rintro rfl
  rw [Nat.dvd_iff_mod_eq_zero] at hpm
  omega

private theorem adjacent_factors_ne {m p q : ℕ} (hp : p.Prime)
    (hpm : p ∣ m) (hqm : q ∣ m + 1) : p ≠ q := by
  rintro rfl
  have h := Nat.dvd_sub hqm hpm
  have hle := Nat.le_of_dvd (by omega : 0 < m + 1 - m) h
  have := hp.two_le
  omega

private theorem endpoint_factors {m : ℕ} (hm : 2 ≤ m)
    (hmp : ¬ m.Prime) (hmp2 : ¬ (m + 2).Prime) :
    ∃ p q, p.Prime ∧ p ∣ m ∧ q.Prime ∧ q ∣ m + 2 ∧ p ≠ q := by
  obtain ⟨p, hp, hpd⟩ := prime_factor hm
  obtain ⟨q, hq, hqd⟩ := prime_factor (m := m + 2) (by omega)
  by_cases hpq : p = q
  · subst q
    have htwo : p = 2 := by
      have h := Nat.dvd_sub hqd hpd
      have hle := Nat.le_of_dvd (by omega : 0 < m + 2 - m) h
      have := hp.two_le
      omega
    subst p
    by_cases h4 : m % 4 = 2
    · obtain ⟨p, hp, hpd, hp2⟩ := odd_prime_factor hm hmp h4
      exact ⟨p, 2, hp, hpd, Nat.prime_two, hqd, hp2⟩
    · have he := Nat.dvd_iff_mod_eq_zero.mp hpd
      obtain ⟨q, hq, hqd, hq2⟩ := odd_prime_factor (m := m + 2) (by omega) hmp2 (by omega)
      exact ⟨2, q, Nat.prime_two, hpd, hq, hqd, hq2.symm⟩
  · exact ⟨p, q, hp, hpd, hq, hqd, hpq⟩

theorem length_up_to_three_grimm_ok : LengthUpToThreeAllNGrimmEliminatorSpec := by
  classical
  intro n k hn hk hk3 hnot
  by_cases h : k = 3
  · subst k
    have ha : ¬ (n + 1).Prime := hnot 1 (by decide)
    have hb : ¬ (n + 1 + 2).Prime := by
      simpa only [Nat.add_assoc] using hnot 3 (by decide)
    obtain ⟨p, r, hp, hpd, hr, hrd, hpr⟩ := endpoint_factors (m := n + 1) (by omega) ha hb
    obtain ⟨q, hq, hqd⟩ := prime_factor (m := n + 1 + 1) (by omega)
    have hpq := adjacent_factors_ne hp hpd hqd
    have hqr := adjacent_factors_ne hq hqd hrd
    let f (i : Fin 3) := if i.val = 0 then p else if i.val = 1 then q else r
    refine ⟨f, ?_, ?_⟩
    · intro a b he
      fin_cases a <;> fin_cases b <;> simp_all [f, hpq, hpr, hqr]
    · intro i
      fin_cases i
      · exact ⟨hp, by simpa [f] using hpd⟩
      · exact ⟨hq, hqd⟩
      · exact ⟨hr, by simpa [f, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrd⟩
  · have hf (i : Fin k) := prime_factor (m := n + i.val + 1) (by omega)
    choose p hp using hf
    refine ⟨p, ?_, hp⟩
    intro i j hij
    by_contra hne
    have hv (a b : Fin k) (hab : a.val < b.val) : p a ≠ p b := by
      have hstep : n + b.val + 1 = (n + a.val + 1) + 1 := by omega
      exact adjacent_factors_ne (hp a).1 (hp a).2 (hstep ▸ (hp b).2)
    have hval : i.val ≠ j.val := fun h => hne (Fin.ext h)
    rcases lt_or_gt_of_ne hval with hlt | hgt
    · exact hv i j hlt hij
    · exact hv j i hgt hij.symm

#print axioms length_up_to_three_grimm_ok

end GrimmConjectureDag.LengthUpToThreeAllNGrimmEliminator

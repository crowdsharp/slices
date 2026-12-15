import TwinPrimesDag.Specs
import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.Ring

namespace TwinPrimesDag.ClementWilsonTwinCriterionAdapter

private theorem wilson {n : ℕ} (hn : 2 ≤ n) :
    Nat.Prime n ↔ n ∣ Nat.factorial (n - 1) + 1 := by
  rw [Nat.prime_iff_fac_equiv_neg_one (by omega : n ≠ 1),
    ← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, eq_neg_iff_add_eq_zero]

private theorem shift {n : ℕ} (hn : 2 ≤ n) :
    n + 2 ∣ 4 * (Nat.factorial (n - 1) + 1) + n ↔
    n + 2 ∣ 2 * (Nat.factorial (n + 2 - 1) + 1) := by
  rw [← Nat.dvd_add_left (Nat.dvd_mul_right (n + 2) (2 * (n - 1) * Nat.factorial (n - 1))),
      ← Nat.dvd_add_left (dvd_refl (n + 2)) (b := 2 * _)]
  congr 1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
  simp only [show k + 1 + 2 - 1 = k + 1 + 1 by omega, Nat.add_sub_cancel,
    Nat.factorial_succ]
  ring

private theorem odd_of_test {n : ℕ} (hn : 2 ≤ n)
    (hd : n + 2 ∣ 4 * (Nat.factorial (n - 1) + 1) + n) : Odd n := by
  rw [Nat.odd_iff]
  by_contra he
  have h4 : 4 ≤ n := by
    by_contra h
    have : n = 2 := by omega
    subst n
    exact (by decide : ¬ 2 + 2 ∣ 4 * (Nat.factorial (2 - 1) + 1) + 2) hd
  let m := n / 2 + 1
  have hm : m ∣ n + 2 := ⟨2, by unfold m; omega⟩
  have hf : m ∣ Nat.factorial (n - 1) :=
    Nat.dvd_factorial (by unfold m; omega) (by unfold m; omega)
  have h := hm.trans hd
  rw [show 4 * (Nat.factorial (n - 1) + 1) + n =
    4 * Nat.factorial (n - 1) + (n + 4) by ring] at h
  have h' := (Nat.dvd_add_right (dvd_mul_of_dvd_right hf 4)).mp h
  have hm2 : m ∣ 2 := (Nat.dvd_add_right hm).mp (show m ∣ n + 2 + 2 from h')
  have := Nat.le_of_dvd (by decide : 0 < 2) hm2
  unfold m at this
  omega

theorem clement_wilson_twin_ok : TwinPrimesDag.Specs.ClementWilsonTwinCriterionAdapterSpec := by
  intro n hn
  have hw := wilson (show 2 ≤ n + 2 by omega)
  constructor
  · rintro ⟨hp, hq⟩
    have ho := (hq.odd_of_ne_two (by omega))
    rw [Nat.odd_iff] at ho
    have hc : Nat.Coprime n (n + 2) := by
      rw [Nat.add_comm, Nat.coprime_add_self_right, Nat.coprime_two_right, Nat.odd_iff]
      omega
    exact hc.mul_dvd_of_dvd_of_dvd
      (dvd_add (dvd_mul_of_dvd_right ((wilson hn).mp hp) 4) (dvd_refl n))
      ((shift hn).mpr (dvd_mul_of_dvd_right (hw.mp hq) 2))
  · intro h
    have ha := (Nat.dvd_mul_right n (n + 2)).trans h
    have hb := (Nat.dvd_mul_left (n + 2) n).trans h
    have ho := odd_of_test hn hb
    have hc : Nat.Coprime n 4 := (Nat.coprime_two_right.mpr ho).pow_right 2
    have hc' : Nat.Coprime (n + 2) 2 := by
      rw [Nat.coprime_two_right, Nat.odd_iff]
      rw [Nat.odd_iff] at ho
      omega
    exact ⟨(wilson hn).mpr (hc.dvd_of_dvd_mul_left ((Nat.dvd_add_left (dvd_refl n)).mp ha)),
      hw.mpr (hc'.dvd_of_dvd_mul_left ((shift hn).mp hb))⟩

end TwinPrimesDag.ClementWilsonTwinCriterionAdapter

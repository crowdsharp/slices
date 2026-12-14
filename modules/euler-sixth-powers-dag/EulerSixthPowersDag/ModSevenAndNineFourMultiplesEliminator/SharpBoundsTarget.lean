import EulerSixthPowersDag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.IntervalCases

open scoped Classical

namespace EulerSixthPowersDag.ModSevenAndNineFourMultiplesEliminator


private lemma sixth_mod_seven (x : ℕ) :
    x^6 % 7 = if ¬ 7 ∣ x then 1 else 0 := by
  rw [Nat.pow_mod]
  simp only [Nat.dvd_iff_mod_eq_zero]
  have hx : x % 7 < 7 := Nat.mod_lt _ (by decide)
  generalize x % 7 = r at *
  interval_cases r <;> decide

private lemma sixth_mod_nine (x : ℕ) :
    x^6 % 9 = if ¬ 3 ∣ x then 1 else 0 := by
  rw [Nat.pow_mod]
  simp only [Nat.dvd_iff_mod_eq_zero]
  have he : x % 3 = (x % 9) % 3 := by omega
  simp only [he]
  have hx : x % 9 < 9 := Nat.mod_lt _ (by decide)
  generalize x % 9 = r at *
  interval_cases r <;> decide

private lemma count_divisible (d q : ℕ) (hd : 1 < d) (hq : 5 < q)
    (hpow : ∀ x : ℕ, x^6 % q = if ¬ d ∣ x then 1 else 0)
    (a : Fin 5 → ℕ) (b : ℕ)
    (hg : Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (Nat.gcd (a 0) (a 1)) (a 2)) (a 3)) (a 4)) b = 1)
    (hSum : ∑ i : Fin 5, (a i)^6 = b^6) :
    ¬ d ∣ b ∧ (Finset.univ.filter (fun i => d ∣ a i)).card = 4 := by
  let N := Finset.univ.filter (fun i => ¬ d ∣ a i)
  have hN : N.card ≤ 5 := by simpa using Finset.card_le_univ N
  have hmod : (∑ i : Fin 5, (a i)^6) % q = N.card % q := by
    rw [Finset.sum_nat_mod]
    simp only [hpow, Finset.sum_boole, Nat.cast_id, N]
  have hcard : N.card = if ¬d ∣ b then 1 else 0 := by
    rw [hSum, Nat.mod_eq_of_lt (hN.trans_lt hq), hpow] at hmod
    exact hmod.symm
  have hnb : ¬ d ∣ b := by
    intro hb
    have hz : N.card = 0 := by simpa [hb] using hcard
    have ha (i : Fin 5) : d ∣ a i := by
      by_contra hi
      have hm : i ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩
      have hpos := Finset.card_pos.mpr (show N.Nonempty from ⟨i,hm⟩)
      omega
    have hG := Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd (Nat.dvd_gcd
      (ha 0) (ha 1)) (ha 2)) (ha 3)) (ha 4)) hb
    rw [hg] at hG
    exact (by omega : ¬ d ≤ 1) (Nat.le_of_dvd (by decide) hG)
  have hOne : N.card = 1 := by simpa [hnb] using hcard
  have hComplement := Finset.card_filter_add_card_filter_not
    (p := fun i : Fin 5 => d ∣ a i) (s := Finset.univ)
  change (Finset.univ.filter (fun i : Fin 5 => d ∣ a i)).card + N.card =
    (Finset.univ : Finset (Fin 5)).card at hComplement
  rw [Finset.card_univ, Fintype.card_fin] at hComplement
  exact ⟨hnb,by omega⟩

theorem mod7_mod9_sixth_powers_ok : EulerSixthPowersDag.Specs.ModSevenAndNineFourMultiplesEliminatorSpec := by

  intro a b _hb hg h
  have hSum : ∑ i : Fin 5, (a i)^6 = b^6 := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change (a 0)^6 + ((a 1)^6 + ((a 2)^6 + ((a 3)^6 + (a 4)^6))) = b^6
    omega
  obtain ⟨h7, hc7⟩ := count_divisible 7 7 (by decide) (by decide) sixth_mod_seven a b hg hSum
  obtain ⟨h3, hc3⟩ := count_divisible 3 9 (by decide) (by decide) sixth_mod_nine a b hg hSum
  exact ⟨fun h => h7 (Nat.dvd_of_mod_eq_zero h),
    fun h => h3 (Nat.dvd_of_mod_eq_zero h), hc7, hc3⟩


end EulerSixthPowersDag.ModSevenAndNineFourMultiplesEliminator

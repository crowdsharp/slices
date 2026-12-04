import BrunTitchmarsh.SieveWeights
import BrunTitchmarsh.IntegerWheelIntervals
import Mathlib.NumberTheory.Primorial

/-! The support-based sifted set is exactly the manuscript's primorial gcd set. -/
namespace BrunTitchmarsh
open Finset

theorem coprime_primorial_iff (n N : ℕ) :
    n.Coprime (primorial N) ↔ ∀ p : ℕ, p.Prime → p ≤ N → ¬p ∣ n := by
  classical
  rw [primorial, Nat.coprime_prod_right_iff]
  constructor
  · intro h p hp hpN
    exact hp.coprime_iff_not_dvd.mp (h p (mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩)).symm
  · intro h p hp
    obtain ⟨hpN,hprime⟩ := mem_filter.mp hp
    exact (hprime.coprime_iff_not_dvd.mpr (h p hprime (Nat.lt_succ_iff.mp (mem_range.mp hpN)))).symm

theorem sieveSupport_sifted_iff_primorial {M N n : ℕ} (hnM : n.Coprime M) :
    (∀ d ∈ sieveSupport M N, d ∣ n → d = 1) ↔ n.Coprime (primorial N) := by
  classical
  rw [coprime_primorial_iff]
  constructor
  · intro h p hp hpN hpn
    have hps : p ∈ sieveSupport M N :=
      mem_sieveSupport.mpr ⟨hpN,hp.squarefree,hnM.of_dvd_left hpn⟩
    exact hp.ne_one (h p hps hpn)
  · intro h d hd hdn
    by_contra hd1
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hd1
    have hpN := (Nat.le_of_dvd (Nat.pos_of_ne_zero (sieveSupport_nonzero hd)) hpd).trans
      (mem_sieveSupport.mp hd).1
    exact h p hp hpN (hpd.trans hdn)

theorem sifted_wheelInterval_eq_primorial {M N : ℕ} {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    siftedSet (wheelInterval M α β) (sieveSupport M N) =
      wheelInterval (primorial N*M) α β := by
  ext n
  simp only [siftedSet, mem_filter, mem_wheelInterval hα hβ, Nat.coprime_mul_iff_right]
  constructor
  · rintro ⟨⟨hl,hu,hM⟩,hs⟩
    exact ⟨hl,hu,(sieveSupport_sifted_iff_primorial hM).mp hs,hM⟩
  · rintro ⟨hl,hu,hP,hM⟩
    exact ⟨⟨hl,hu,hM⟩,(sieveSupport_sifted_iff_primorial hM).mpr hP⟩

theorem sifted_wheelInterval_card_integer {M N : ℕ} {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (siftedSet (wheelInterval M α β) (sieveSupport M N)).card =
      (integerWheelInterval (primorial N*M) α β).card := by
  rw [sifted_wheelInterval_eq_primorial hα hβ, integerWheelInterval_card_nat hα hβ]

theorem coprime_real_primorial_iff (n : ℕ) (W : ℝ) :
    n.Coprime (primorial ⌊W⌋₊) ↔ ∀ p : ℕ, p.Prime → (p : ℝ) ≤ W → ¬p ∣ n := by
  classical
  rw [coprime_primorial_iff]
  constructor
  · intro h p hp hpW
    exact h p hp (Nat.le_floor hpW)
  · intro h p hp hpW
    have hW : 0 ≤ W := by
      by_contra hn
      have hf : ⌊W⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
      rw [hf] at hpW
      exact hp.ne_zero (by omega)
    exact h p hp ((Nat.le_floor_iff hW).mp hpW)

theorem mem_integer_primorial_interval {M : ℕ} {W α β : ℝ} {z : ℤ} :
    z ∈ integerWheelInterval (primorial ⌊W⌋₊*M) α β ↔
      α < (z : ℝ) ∧ (z : ℝ) ≤ β ∧ Int.gcd z (primorial ⌊W⌋₊*M) = 1 :=
  mem_integerWheelInterval

end BrunTitchmarsh

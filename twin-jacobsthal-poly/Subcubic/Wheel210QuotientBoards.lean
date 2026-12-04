import Subcubic.Wheel210OpenIntervals
import Subcubic.PowerOddBoard
import Subcubic.OddRichert

/-! Exact transport of the actual open odd interval through multiplication
by a sifted prime. Both real endpoints remain strict. -/
namespace Subcubic.Wheel210
open Oppermann Finset

theorem sifted_coprime_210 {z : ℝ} {a : ℕ} (hz : 7 < z)
    (ha : Sifted z a) : a.Coprime 210 := by
  have h2 : a.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr
    (ha 2 Nat.prime_two (by norm_num; linarith))).symm
  have h3 : a.Coprime 3 := ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr
    (ha 3 (by norm_num) (by norm_num; linarith))).symm
  have h5 : a.Coprime 5 := ((by norm_num : Nat.Prime 5).coprime_iff_not_dvd.mpr
    (ha 5 (by norm_num) (by norm_num; linarith))).symm
  have h7 : a.Coprime 7 := ((by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr
    (ha 7 (by norm_num) (by norm_num; exact hz))).symm
  exact ((h2.mul_right h3).mul_right h5).mul_right h7

theorem sifted_mul_large_prime_iff {z : ℝ} {p m : ℕ}
    (hp : p.Prime) (hzp : z ≤ (p : ℝ)) :
    Sifted z (p*m) ↔ Sifted z m := by
  constructor
  · intro h q hq hqz hqm
    exact h q hq hqz (dvd_mul_of_dvd_right hqm p)
  · intro h q hq hqz hqm
    rcases hq.dvd_mul.mp hqm with hqp | hqm
    · have heq : q = p := (Nat.dvd_prime hp).mp hqp |>.resolve_left hq.ne_one
      subst q
      exact (not_lt_of_ge hzp) hqz
    · exact h q hq hqz hqm

theorem sifted_divisible_comm (A : Finset ℕ) (p : ℕ) (z : ℝ) :
    siftedSet (divisibleSet A p) z = divisibleSet (siftedSet A z) p := by
  classical
  ext a
  simp only [siftedSet, divisibleSet, mem_filter]
  tauto

theorem sifted_odd_interval_quotient_image {X U z : ℝ} {p : ℕ}
    (hX : 0 ≤ X) (hXU : X < U) (hz : 7 < z)
    (hp : p.Prime) (hzp : z ≤ (p : ℝ)) :
    siftedSet (divisibleSet (oddRealInterval X U) p) z =
      (siftedSet (openInterval 210 (X/p) (U/p)) z).image (fun m => p*m) := by
  classical
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hX' : 0 ≤ X/(p : ℝ) := div_nonneg hX hpR.le
  have hU' : 0 < U/(p : ℝ) := div_pos (hX.trans_lt hXU) hpR
  ext a
  simp only [siftedSet, divisibleSet, mem_filter, mem_image]
  constructor
  · rintro ⟨⟨ha, ⟨m, rfl⟩⟩, hs⟩
    obtain ⟨hl, hu, _⟩ := mem_oddRealInterval.mp ha
    have hm := (sifted_mul_large_prime_iff hp hzp).mp hs
    refine ⟨m, ⟨(mem_openInterval hX' hU').mpr ⟨?_, ?_, sifted_coprime_210 hz hm⟩, hm⟩, rfl⟩
    · apply (div_lt_iff₀ hpR).mpr
      simpa only [Nat.cast_mul, mul_comm] using hl
    · apply (lt_div_iff₀ hpR).mpr
      simpa only [Nat.cast_mul, mul_comm] using hu
  · rintro ⟨m, ⟨hm, hs⟩, rfl⟩
    obtain ⟨hl, hu, _⟩ := (mem_openInterval hX' hU').mp hm
    have ha := (sifted_mul_large_prime_iff hp hzp).mpr hs
    refine ⟨⟨mem_oddRealInterval.mpr ⟨?_, ?_, sifted_odd (by linarith) ha⟩,
      dvd_mul_right p m⟩, ha⟩
    · simpa only [Nat.cast_mul, mul_comm] using (div_lt_iff₀ hpR).mp hl
    · simpa only [Nat.cast_mul, mul_comm] using (lt_div_iff₀ hpR).mp hu

theorem sifted_odd_interval_quotient_card {X U z : ℝ} {p : ℕ}
    (hX : 0 ≤ X) (hXU : X < U) (hz : 7 < z)
    (hp : p.Prime) (hzp : z ≤ (p : ℝ)) :
    (siftedSet (divisibleSet (oddRealInterval X U) p) z).card =
      (siftedSet (openInterval 210 (X/p) (U/p)) z).card := by
  rw [sifted_odd_interval_quotient_image hX hXU hz hp hzp]
  apply card_image_of_injective
  intro a b h
  exact Nat.eq_of_mul_eq_mul_left hp.pos h

theorem sifted_power_interval_quotient_card {β x z : ℝ} {p : ℕ}
    (hx : 0 ≤ x) (hwidth : x^β < (x+1)^β-1) (hz : 7 < z)
    (hp : p.Prime) (hzp : z ≤ (p : ℝ)) :
    (siftedSet (divisibleSet (powerOddInterval β x) p) z).card =
      (siftedSet (openInterval 210 (x^β/p) (((x+1)^β-1)/p)) z).card :=
  sifted_odd_interval_quotient_card (Real.rpow_nonneg hx β) hwidth hz hp hzp

end Subcubic.Wheel210

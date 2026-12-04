import TwinJacobsthal.AffineResidueCounting
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.IntervalCases

namespace TwinBrunSieve
open scoped BigOperators

theorem twinPrime_mod_six {p : ℕ} (hp : p.Prime) (hp2 : (p+2).Prime) (h3 : 3 < p) :
    p % 6 = 5 := by
  have ho : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hn3 : ¬ 3 ∣ p := by
    intro h
    rcases hp.eq_one_or_self_of_dvd 3 h with h | h <;> omega
  have hn32 : ¬ 3 ∣ p+2 := by
    intro h
    rcases hp2.eq_one_or_self_of_dvd 3 h with h | h <;> omega
  have hn : p % 3 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hn3
  have hn2 : (p+2) % 3 ≠ 0 := by simpa [Nat.dvd_iff_mod_eq_zero] using hn32
  have hm2 : p % 6 % 2 = 1 := by
    simpa only [Nat.mod_mod_of_dvd p (by decide : 2 ∣ 6)] using ho
  have hm3 : p % 6 % 3 ≠ 0 := by
    simpa only [Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6)] using hn
  have hm32 : (p % 6+2) % 3 ≠ 0 := by
    have he : (p % 6+2) % 3 = (p+2) % 3 := by
      rw [Nat.add_mod, Nat.mod_mod_of_dvd p (by decide : 3 ∣ 6), ← Nat.add_mod]
    rwa [he]
  have hlt := Nat.mod_lt p (by decide : 0 < 6)
  interval_cases h : p % 6 <;> norm_num [h] at *

theorem twinPrime_mod_six_parametrization {p : ℕ}
    (hp : p.Prime) (hp2 : (p+2).Prime) (h3 : 3 < p) :
    ∃ t : ℕ, 1 ≤ t ∧ p+1 = 6*t ∧ p+2 = 6*t+1 := by
  have h := twinPrime_mod_six hp hp2 h3
  refine ⟨p/6+1, by omega, ?_, ?_⟩ <;> omega

/-- Exact floor endpoints; no integer-length +1 is introduced. -/
theorem modSix_span_lt (x y : ℝ) :
    ((⌊(x+y+1)/6⌋ : ℤ) : ℝ) - ((⌊(x+1)/6⌋ : ℤ)+1 : ℝ) < y/6 := by
  have hu := Int.floor_le ((x+y+1)/6)
  have hl := Int.lt_floor_add_one ((x+1)/6)
  linarith

theorem modSix_floor_membership (x y : ℝ) (t : ℤ) :
    x < 6*(t : ℝ)-1 ∧ 6*(t : ℝ)-1 ≤ x+y ↔
      ⌊(x+1)/6⌋+1 ≤ t ∧ t ≤ ⌊(x+y+1)/6⌋ := by
  rw [Int.add_one_le_iff, Int.floor_lt, Int.le_floor]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

/-- Canonical residues avoiding r=0 and r=-2 for an odd modulus. -/
def twinAllowed (p : ℕ) : Finset ℕ := ((Finset.range p).erase 0).erase (p-2)

theorem twinAllowed_card {p : ℕ} (hp : 3 ≤ p) : (twinAllowed p).card = p-2 := by
  have h0 : 0 ∈ Finset.range p := Finset.mem_range.mpr (by omega)
  have h2 : p-2 ∈ (Finset.range p).erase 0 := by
    simp only [Finset.mem_erase, Finset.mem_range]
    omega
  rw [twinAllowed, Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h0, Finset.card_range]
  omega

theorem mem_twinAllowed {p r : ℕ} :
    r ∈ twinAllowed p ↔ r < p ∧ r ≠ 0 ∧ r ≠ p-2 := by
  simp only [twinAllowed, Finset.mem_erase, Finset.mem_range]
  tauto

theorem mem_twinAllowed_iff_not_dvd {p r : ℕ} (hp : 3 ≤ p) (hr : r < p) :
    r ∈ twinAllowed p ↔ ¬ p ∣ r ∧ ¬ p ∣ r+2 := by
  rw [mem_twinAllowed]
  constructor
  · rintro ⟨_, hr0, hr2⟩
    constructor
    · intro h
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) h
      omega
    · intro h
      have he := Nat.eq_of_dvd_of_lt_two_mul (by omega : r+2 ≠ 0) h (by omega : r+2 < 2*p)
      omega
  · rintro ⟨hn0, hn2⟩
    refine ⟨hr, ?_, ?_⟩
    · intro h
      exact hn0 (h ▸ dvd_zero p)
    · intro h
      have he : r+2 = p := by omega
      exact hn2 (he ▸ dvd_refl p)

theorem prime_coprime_six {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : Nat.Coprime 6 p := by
  apply Nat.Coprime.symm
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  rw [show (6 : ℕ) = 2*3 by decide] at h
  rcases hp.dvd_mul.mp h with h | h
  · have := Nat.le_of_dvd (by norm_num : 0 < (2 : ℕ)) h
    omega
  · have := Nat.le_of_dvd (by norm_num : 0 < (3 : ℕ)) h
    omega

/-- The progression is written 6s+5, i.e. t=s+1 in p=6t-1. -/
def modSixAllowed (p : ℕ) : Finset ℕ :=
  TwinJacobsthal.affineResiduePreimage 6 5 p (twinAllowed p)

theorem modSixAllowed_card {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    (modSixAllowed p).card = p-2 := by
  rw [modSixAllowed, TwinJacobsthal.affineResiduePreimage_card 6 5 p hp.pos
    (prime_coprime_six hp h5) (twinAllowed p)
    (fun _ hr => (mem_twinAllowed.mp hr).1)]
  exact twinAllowed_card (by omega)

/-- Reuses the companion project's general CRT theorem with the actual
modulo-six local sets; no cardinality assertion is postulated. -/
theorem modSix_crt_card (S : Finset ℕ)
    (hp : ∀ p ∈ S, p.Prime) (h5 : ∀ p ∈ S, 5 ≤ p) :
    (TwinJacobsthal.crtAllowedResidues S modSixAllowed).card = ∏ p ∈ S, (p-2) := by
  have hc : Set.Pairwise (S : Set ℕ) Nat.Coprime := by
    intro p hpS q hqS hpq
    exact (hp p hpS).coprime_iff_not_dvd.mpr (by
      intro h
      have he := (hp q hqS).eq_one_or_self_of_dvd p h
      rcases he with he | he
      · have := (hp p hpS).two_le
        omega
      · exact hpq he)
  rw [TwinJacobsthal.crtAllowedResidues_card S modSixAllowed
    (fun p h => (hp p h).pos) hc
    (fun _ _ _ h => TwinJacobsthal.affineResiduePreimage_bounded h)]
  exact Finset.prod_congr rfl (fun p h => modSixAllowed_card (hp p h) (h5 p h))

end TwinBrunSieve

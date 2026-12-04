import BrunTitchmarsh.RealLevelSieve

/-! Exact treatment of the open integer endpoints in the application corollary. -/
namespace BrunTitchmarsh
open Finset

def openNatPrimeInterval (a b : ℕ) : Finset ℕ := (Ioo a b).filter Nat.Prime
noncomputable def openNatPrimeCount (a b : ℕ) : ℝ := (openNatPrimeInterval a b).card

theorem mem_openNatPrimeInterval {a b p : ℕ} :
    p ∈ openNatPrimeInterval a b ↔ p.Prime ∧ a < p ∧ p < b := by
  simp only [openNatPrimeInterval, mem_filter, mem_Ioo]
  tauto

theorem openNatPrimeInterval_trim (a L : ℕ) :
    openNatPrimeInterval a (a + L + 1) = primeInterval (a : ℝ) (L : ℝ) := by
  ext p
  rw [mem_openNatPrimeInterval, mem_primeInterval]
  have he : (a : ℝ) + L = (a + L : ℕ) := by push_cast; rfl
  rw [he]
  norm_cast
  constructor
  · rintro ⟨hp, hl, hu⟩
    exact ⟨hp, hl, by omega⟩
  · rintro ⟨hp, hl, hu⟩
    exact ⟨hp, hl, by omega⟩

theorem openNatPrimeCount_trim (a L : ℕ) :
    openNatPrimeCount a (a + L + 1) = intervalPrimeCount (a : ℝ) (L : ℝ) := by
  unfold openNatPrimeCount intervalPrimeCount
  rw [openNatPrimeInterval_trim, primeInterval_card_eq_primeCounting_sub (by positivity) (by positivity)]

theorem openNatPrimeInterval_close {a L : ℕ} (hb : ¬(a + L).Prime) :
    openNatPrimeInterval a (a + L) = primeInterval (a : ℝ) (L : ℝ) := by
  ext p
  rw [mem_openNatPrimeInterval, mem_primeInterval]
  have he : (a : ℝ) + L = (a + L : ℕ) := by push_cast; rfl
  rw [he]
  norm_cast
  constructor
  · rintro ⟨hp, hl, hu⟩
    exact ⟨hp, hl, hu.le⟩
  · rintro ⟨hp, hl, hu⟩
    refine ⟨hp, hl, lt_of_le_of_ne hu ?_⟩
    intro h
    exact hb (h ▸ hp)

theorem openNatPrimeCount_close {a L : ℕ} (hb : ¬(a + L).Prime) :
    openNatPrimeCount a (a + L) = intervalPrimeCount (a : ℝ) (L : ℝ) := by
  unfold openNatPrimeCount intervalPrimeCount
  rw [openNatPrimeInterval_close hb, primeInterval_card_eq_primeCounting_sub (by positivity) (by positivity)]

theorem primeCounting_card_identity {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ((primeInterval x y).card : ℝ) = intervalPrimeCount x y := by
  rw [primeInterval_card_eq_primeCounting_sub hx hy]
  rfl

end BrunTitchmarsh

import BrunTitchmarsh.NaturalProgression
import BrunTitchmarsh.PrimeCounting

/-! Actual prime counts in integer residue classes and exact interval identities. -/
namespace BrunTitchmarsh
open Finset

noncomputable def progressionPrimeInterval (k : ℕ) (a : ℤ) (x y : ℝ) : Finset ℕ :=
  (primeInterval x y).filter (fun p => Int.ModEq k a p)

theorem mem_progressionPrimeInterval {k p : ℕ} {a : ℤ} {x y : ℝ} :
    p ∈ progressionPrimeInterval k a x y ↔
      p.Prime ∧ x < (p : ℝ) ∧ (p : ℝ) ≤ x+y ∧ Int.ModEq k a p := by
  simp only [progressionPrimeInterval, mem_filter, mem_primeInterval, and_assoc]

def progressionPrimesLE (k : ℕ) (a : ℤ) (N : ℕ) : Finset ℕ :=
  (primesLE N).filter (fun p => Int.ModEq k a p)

def progressionPrimeCounting (k : ℕ) (a : ℤ) (N : ℕ) : ℕ :=
  (progressionPrimesLE k a N).card

theorem mem_progressionPrimesLE {k p N : ℕ} {a : ℤ} :
    p ∈ progressionPrimesLE k a N ↔ p ≤ N ∧ p.Prime ∧ Int.ModEq k a p := by
  simp only [progressionPrimesLE, mem_filter, mem_primesLE, and_assoc]

theorem progressionPrimesLE_mono (k : ℕ) (a : ℤ) {N M : ℕ} (hNM : N ≤ M) :
    progressionPrimesLE k a N ⊆ progressionPrimesLE k a M := by
  intro p hp
  obtain ⟨hpN,hp,ha⟩ := mem_progressionPrimesLE.mp hp
  exact mem_progressionPrimesLE.mpr ⟨hpN.trans hNM,hp,ha⟩

theorem progressionPrimeInterval_eq_sdiff (k : ℕ) (a : ℤ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    progressionPrimeInterval k a x y =
      progressionPrimesLE k a ⌊x+y⌋₊ \ progressionPrimesLE k a ⌊x⌋₊ := by
  ext p
  simp only [progressionPrimeInterval, primeInterval_eq_sdiff hx hy, progressionPrimesLE,
    mem_filter, mem_sdiff]
  tauto

theorem progressionPrimeInterval_card_eq_sub (k : ℕ) (a : ℤ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (progressionPrimeInterval k a x y).card =
      progressionPrimeCounting k a ⌊x+y⌋₊ - progressionPrimeCounting k a ⌊x⌋₊ := by
  rw [progressionPrimeInterval_eq_sdiff k a hx hy,
    card_sdiff_of_subset (progressionPrimesLE_mono k a (Nat.floor_mono (by linarith : x ≤ x+y)))]
  rfl

noncomputable def progressionPrimeCount (k : ℕ) (a : ℤ) (x y : ℝ) : ℝ :=
  ((progressionPrimeInterval k a x y).card : ℝ)

theorem progressionPrimeCount_eq_sub (k : ℕ) (a : ℤ) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    progressionPrimeCount k a x y =
      (progressionPrimeCounting k a ⌊x+y⌋₊ - progressionPrimeCounting k a ⌊x⌋₊ : ℕ) := by
  unfold progressionPrimeCount
  rw [progressionPrimeInterval_card_eq_sub k a hx hy]

theorem progressionPrimeInterval_small_real (k : ℕ) (a : ℤ) (x y W : ℝ) :
    (progressionPrimeInterval k a x y).filter (fun p : ℕ => (p : ℝ) ≤ W) =
      progressionPrimeInterval k a x (max x (min (x+y) W)-x) := by
  ext p
  simp only [mem_filter, mem_progressionPrimeInterval, add_sub_cancel,
    le_max_iff, le_min_iff]
  constructor
  · rintro ⟨⟨hp,hl,hu,ha⟩,hw⟩
    exact ⟨hp,hl,Or.inr ⟨hu,hw⟩,ha⟩
  · rintro ⟨hp,hl,hu,ha⟩
    rcases hu with h | ⟨hu,hw⟩
    · exact False.elim ((not_le_of_gt hl) h)
    · exact ⟨⟨hp,hl,hu,ha⟩,hw⟩

theorem progressionPrimeInterval_small_floor (k : ℕ) (a : ℤ) (x y : ℝ)
    {W : ℝ} (hW : 0 ≤ W) :
    (progressionPrimeInterval k a x y).filter (fun p => p ≤ ⌊W⌋₊) =
      progressionPrimeInterval k a x (max x (min (x+y) W)-x) := by
  rw [← progressionPrimeInterval_small_real]
  ext p
  simp only [mem_filter, Nat.le_floor_iff hW]

theorem progressionPrimeInterval_small_empty (k : ℕ) (a : ℤ) (x y : ℝ)
    {W : ℝ} (hWx : W ≤ x) :
    (progressionPrimeInterval k a x y).filter (fun p : ℕ => (p : ℝ) ≤ W) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro p hp
  obtain ⟨hp,hpW⟩ := mem_filter.mp hp
  have hl := (mem_progressionPrimeInterval.mp hp).2.1
  linarith

theorem progressionPrimeInterval_one (a : ℤ) (x y : ℝ) :
    progressionPrimeInterval 1 a x y = primeInterval x y := by
  simp [progressionPrimeInterval, Int.ModEq]

theorem progressionPrimeCounting_one (a : ℤ) (N : ℕ) :
    progressionPrimeCounting 1 a N = Nat.primeCounting N := by
  simp [progressionPrimeCounting, progressionPrimesLE, Int.ModEq, primesLE_card]

end BrunTitchmarsh

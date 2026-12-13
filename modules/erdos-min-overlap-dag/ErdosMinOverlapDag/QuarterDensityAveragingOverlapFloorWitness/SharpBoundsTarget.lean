import ErdosMinOverlapDag.Specs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

open scoped Classical

namespace ErdosMinOverlapDag.QuarterDensityAveragingOverlapFloorWitness


theorem quarter_avg_overlap_ok : ErdosMinOverlapDag.Specs.QuarterDensityAveragingOverlapFloorWitnessSpec := by
  intro n A hn hA
  let P := A.product (Finset.univ \ A)
  let D (p : Fin (2 * n) × Fin (2 * n)) : ℤ := (p.1.val : ℤ) - (p.2.val : ℤ)
  let I := Finset.Icc (1 - 2 * (n : ℤ)) (2 * (n : ℤ) - 1)
  let count (k : ℤ) := (P.filter (fun p => D p = k)).card
  have hmap : ∀ p ∈ P, D p ∈ I := by
    intro p _
    have h₁ := p.1.isLt
    have h₂ := p.2.isLt
    apply Finset.mem_Icc.mpr
    change 1 - 2 * (n : ℤ) ≤ (p.1.val : ℤ) - (p.2.val : ℤ) ∧
      (p.1.val : ℤ) - (p.2.val : ℤ) ≤ 2 * (n : ℤ) - 1
    omega
  have hnonempty : I.Nonempty := ⟨0, Finset.mem_Icc.mpr (by omega)⟩
  obtain ⟨k, -, hmax⟩ := Finset.exists_max_image I count hnonempty
  have hbound := Finset.card_le_mul_card_image_of_maps_to hmap (count k) hmax
  have hpairs : P.card = n * n := by
    change (A ×ˢ (Finset.univ \ A)).card = n * n
    rw [Finset.card_product, Finset.card_sdiff_of_subset (Finset.subset_univ A),
      Finset.card_univ, Fintype.card_fin, hA, show 2 * n - n = n by omega]
  have hshifts : I.card ≤ 4 * n := by
    dsimp only [I]
    rw [Int.card_Icc]
    omega
  have hmul : n * n ≤ n * (4 * count k) := calc
    n * n = P.card := hpairs.symm
    _ ≤ count k * I.card := hbound
    _ ≤ count k * (4 * n) := Nat.mul_le_mul_left _ hshifts
    _ = n * (4 * count k) := by ac_rfl
  have hcount : n ≤ 4 * count k := Nat.le_of_mul_le_mul_left hmul hn
  have hreal : (n : ℝ) ≤ 4 * (count k : ℝ) := by exact_mod_cast hcount
  refine ⟨k, ?_⟩
  change (1 / 4 : ℝ) * (n : ℝ) ≤ (count k : ℝ)
  linarith only [hreal]

end ErdosMinOverlapDag.QuarterDensityAveragingOverlapFloorWitness

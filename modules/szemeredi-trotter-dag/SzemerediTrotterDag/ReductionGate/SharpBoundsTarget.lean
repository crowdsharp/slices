import SzemerediTrotterDag.Specs
import Mathlib.Tactic.Linarith
namespace SzemerediTrotterDag.ReductionGate
open SzemerediTrotterDag.Specs
theorem reduction_gate_ok : ReductionGateSpec := by
  intro _ crossing prune
  obtain ⟨C, hC, hcross⟩ := crossing
  refine ⟨C + 1, by linarith, ?_⟩
  intro P L hline hdistinct
  let high := L.filter (fun l => 2 ≤ (P.filter (fun p =>
    l.1 * p.1 + l.2.1 * p.2 + l.2.2 = 0)).card)
  have hmeasure : high.card ≤ L.card := (prune P L).1
  have hsplit : (ptLineIncidences P L : ℝ) ≤ L.card + (ptLineIncidences P high : ℝ) :=
    (prune P L).2
  have hone : ∀ l ∈ high, l.1 ≠ 0 ∨ l.2.1 ≠ 0 :=
    fun l hl => hline l (Finset.mem_filter.mp hl).1
  have hpair : ∀ l₁ ∈ high, ∀ l₂ ∈ high, l₁ ≠ l₂ →
      ¬ ∃ c : ℝ, c ≠ 0 ∧ l₂ = (c * l₁.1, c * l₁.2.1, c * l₁.2.2) :=
    fun l₁ h₁ l₂ h₂ => hdistinct l₁ (Finset.mem_filter.mp h₁).1 l₂ (Finset.mem_filter.mp h₂).1
  have hcross' := hcross P high hone hpair (fun l hl => (Finset.mem_filter.mp hl).2)
  have hcards : (high.card : ℝ) ≤ L.card := by exact_mod_cast hmeasure
  have hpc : (0 : ℝ) ≤ P.card := Nat.cast_nonneg _
  have hpow := Real.rpow_le_rpow (mul_nonneg hpc (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left hcards hpc) (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have hbound := mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add hpow (le_refl (P.card : ℝ))) hcards) hC.le
  have hnonneg : 0 ≤ ((P.card : ℝ) * (L.card : ℝ)) ^ ((2 : ℝ) / 3) :=
    Real.rpow_nonneg (mul_nonneg hpc (Nat.cast_nonneg _)) _
  linarith only [hsplit, hcross'.trans hbound, hpc, hnonneg]
#print axioms reduction_gate_ok
end SzemerediTrotterDag.ReductionGate

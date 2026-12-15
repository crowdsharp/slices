import NormalNumbersPiDag.Specs
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace NormalNumbersPiDag.StrictInteriorBitFreqAboveFourWitness
open Specs

theorem interior_pi_bits_n4_ok : StrictInteriorBitFreqAboveFourWitnessSpec := by
  classical
  intro N hN
  let s := Finset.Icc 1 N
  let p (k : ℕ) := Nat.floor ((2 : ℝ) ^ k * Real.pi) % 2 = 1
  have h₁ : Nat.floor ((2 : ℝ) ^ (1 : ℕ) * Real.pi) = 6 := by
    apply Nat.floor_eq_iff (by positivity : 0 ≤ (2 : ℝ) ^ (1 : ℕ) * Real.pi)
      |>.2
    norm_num
    constructor <;> linarith only [Real.pi_gt_d2, Real.pi_lt_d2]
  have h₃ : Nat.floor ((2 : ℝ) ^ (3 : ℕ) * Real.pi) = 25 := by
    apply Nat.floor_eq_iff (by positivity : 0 ≤ (2 : ℝ) ^ (3 : ℕ) * Real.pi)
      |>.2
    norm_num
    constructor <;> linarith only [Real.pi_gt_d2, Real.pi_lt_d2]
  have hgood : 3 ∈ s.filter p := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by decide, by omega⟩, by change Nat.floor ((2 : ℝ) ^ (3 : ℕ) * Real.pi) % 2 = 1; rw [h₃]⟩
  have hbad : 1 ∉ s.filter p := by
    intro hi
    have hp := (Finset.mem_filter.mp hi).2
    change Nat.floor ((2 : ℝ) ^ (1 : ℕ) * Real.pi) % 2 = 1 at hp
    rw [h₁] at hp
    omega
  have hsub : s.filter p ⊂ s := Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.filter_subset p s, fun h => by
      have hi : 1 ∈ s := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
      exact hbad (h.symm ▸ hi)⟩
  have hlt : (s.filter p).card < N := by
    simpa [s, Nat.card_Icc] using Finset.card_lt_card hsub
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  change 0 < ((s.filter p).card : ℝ) / N ∧ ((s.filter p).card : ℝ) / N < 1
  exact ⟨div_pos (by exact_mod_cast Finset.card_pos.mpr ⟨3,hgood⟩) hn,
    (div_lt_one₀ hn).2 (by exact_mod_cast hlt)⟩

#print axioms interior_pi_bits_n4_ok
end NormalNumbersPiDag.StrictInteriorBitFreqAboveFourWitness

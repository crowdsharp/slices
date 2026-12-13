import W12ZModEnergyN12Dag.Specs
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W12ZModEnergyN12Dag.ZeroShiftL2FloorWitness


theorem zmod_zero_l2_ok : W12ZModEnergyN12Dag.Specs.ZeroShiftL2FloorWitnessSpec := by
  intro f _ hmass hpeak
  simp only [sub_zero, ← pow_two]
  let s := (Finset.univ : Finset (ZMod 12)).erase 0
  have hcard : s.card = 11 := by
    simp [s, Finset.card_erase_of_mem, ZMod.card]
  have htail : (∑ i ∈ s, f i) = 1 - f 0 := by
    have h := Finset.sum_erase_add Finset.univ f (Finset.mem_univ (0 : ZMod 12))
    change (∑ i ∈ s, f i) + f 0 = ∑ i : ZMod 12, f i at h
    linarith only [h, hmass]
  have hcs := sq_sum_le_card_mul_sum_sq (s := s) (f := f)
  rw [hcard, htail] at hcs
  norm_num at hcs
  have hsplit := Finset.sum_erase_add Finset.univ
    (fun i : ZMod 12 => f i ^ 2) (Finset.mem_univ (0 : ZMod 12))
  change (∑ i ∈ s, f i ^ 2) + f 0 ^ 2 = ∑ i : ZMod 12, f i ^ 2 at hsplit
  nlinarith only [hcs, hsplit, hpeak, sq_nonneg (f 0 - (1 : ℝ) / 2)]

end W12ZModEnergyN12Dag.ZeroShiftL2FloorWitness

import W12ZModEnergyN3Dag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith

open scoped Classical

namespace W12ZModEnergyN3Dag.OffZeroAutocorrelationCauchySchwarzWitness


theorem zmod_offzero_cs_ok : W12ZModEnergyN3Dag.Specs.OffZeroAutocorrelationCauchySchwarzWitnessSpec := by
  intro f hmass
  let R (d : ZMod 3) := ∑ i : ZMod 3, f i * f (i - d)
  change R 0 ^ 2 + (1 / 2 : ℝ) * (1 - R 0) ^ 2 ≤ ∑ d : ZMod 3, R d ^ 2
  have htranslate (i : ZMod 3) : (∑ d : ZMod 3, f (i - d)) = 1 := by
    calc
      (∑ d : ZMod 3, f (i - d)) = ∑ d : ZMod 3, f d :=
        (Equiv.subLeft i).sum_comp f
      _ = 1 := hmass
  have htotal : (∑ d : ZMod 3, R d) = 1 := by
    simp only [R]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, htranslate, mul_one, hmass]
  let s := (Finset.univ : Finset (ZMod 3)).erase 0
  have hcard : s.card = 2 := by
    simp [s, Finset.card_erase_of_mem, ZMod.card]
  have htail : (∑ d ∈ s, R d) = 1 - R 0 := by
    have h := Finset.sum_erase_add Finset.univ R (Finset.mem_univ (0 : ZMod 3))
    change (∑ d ∈ s, R d) + R 0 = ∑ d : ZMod 3, R d at h
    linarith only [h, htotal]
  have hcs := sq_sum_le_card_mul_sum_sq (s := s) (f := R)
  rw [hcard, htail] at hcs
  norm_num at hcs
  have hsplit := Finset.sum_erase_add Finset.univ
    (fun d : ZMod 3 => R d ^ 2) (Finset.mem_univ (0 : ZMod 3))
  change (∑ d ∈ s, R d ^ 2) + R 0 ^ 2 = ∑ d : ZMod 3, R d ^ 2 at hsplit
  linarith only [hcs, hsplit]

end W12ZModEnergyN3Dag.OffZeroAutocorrelationCauchySchwarzWitness

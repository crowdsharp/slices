import W12ZModEnergyN8Dag.Specs
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Group.Translate
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

namespace W12ZModEnergyN8Dag.OffZeroAutocorrelationCauchySchwarzWitness

-- The correlation-mass and Cauchy–Schwarz steps follow albenweeks, CrowdSharp record 59061.

theorem zmod_offzero_cs_ok : W12ZModEnergyN8Dag.Specs.OffZeroAutocorrelationCauchySchwarzWitnessSpec := by
  intro f hmass
  classical
  let g (d : ZMod 8) : ℝ := ∑ x, f x * f (x - d)
  have hshift (x : ZMod 8) : (∑ d, f (x - d)) = 1 :=
    (Fintype.sum_equiv (Equiv.subLeft x) _ _ (fun _ => rfl)).trans hmass
  have htotal : (∑ d : ZMod 8, g d) = 1 := by
    calc
      _ = ∑ x, ∑ d, f x * f (x - d) := Finset.sum_comm
      _ = 1 := by simp only [← Finset.mul_sum, hshift, mul_one, hmass]
  let s := (Finset.univ : Finset (ZMod 8)).erase 0
  have hcard : s.card = 7 := by
    rw [show s = (Finset.univ : Finset (ZMod 8)).erase 0 from rfl,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
  have hsplit := Finset.sum_erase_add Finset.univ g (Finset.mem_univ (0 : ZMod 8))
  have htail : (∑ d ∈ s, g d) = 1 - g 0 := by
    change (∑ d ∈ s, g d) + g 0 = ∑ d, g d at hsplit
    linarith only [hsplit, htotal]
  have hsq := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) g
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard, htail] at hsq
  norm_num at hsq
  change g 0 ^ 2 + ((1 : ℝ) / 7) * (1 - g 0) ^ 2 ≤ ∑ d, g d ^ 2
  rw [← Finset.sum_erase_add Finset.univ (fun d => g d ^ 2) (Finset.mem_univ (0 : ZMod 8))]
  change g 0 ^ 2 + ((1 : ℝ) / 7) * (1 - g 0) ^ 2 ≤ (∑ d ∈ s, g d ^ 2) + g 0 ^ 2
  nlinarith only [hsq]

#print axioms zmod_offzero_cs_ok

end W12ZModEnergyN8Dag.OffZeroAutocorrelationCauchySchwarzWitness

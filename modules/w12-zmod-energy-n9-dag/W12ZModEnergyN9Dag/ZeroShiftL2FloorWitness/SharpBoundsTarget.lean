import W12ZModEnergyN9Dag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace W12ZModEnergyN9Dag.ZeroShiftL2FloorWitness

-- The erase-zero Cauchy–Schwarz step follows albenweeks, CrowdSharp record 59061.

theorem zmod_zero_l2_ok : W12ZModEnergyN9Dag.Specs.ZeroShiftL2FloorWitnessSpec := by
  intro f _ hmass hhalf
  classical
  let s := (Finset.univ : Finset (ZMod 9)).erase 0
  have hcard : s.card = 8 := by
    rw [show s = (Finset.univ : Finset (ZMod 9)).erase 0 from rfl,
      Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
  have hsplit := Finset.sum_erase_add Finset.univ f (Finset.mem_univ (0 : ZMod 9))
  have htail : (∑ x ∈ s, f x) = 1 - f 0 := by
    change (∑ x ∈ s, f x) + f 0 = ∑ x, f x at hsplit
    linarith only [hsplit, hmass]
  have hsq := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) f
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, hcard, htail] at hsq
  norm_num at hsq
  simp only [sub_zero, ← pow_two]
  rw [← Finset.sum_erase_add Finset.univ (fun x => f x ^ 2) (Finset.mem_univ (0 : ZMod 9))]
  change (9 : ℝ) / 32 ≤ (∑ x ∈ s, f x ^ 2) + f 0 ^ 2
  nlinarith only [hhalf, hsq, sq_nonneg (f 0 - 1 / 2)]

#print axioms zmod_zero_l2_ok

end W12ZModEnergyN9Dag.ZeroShiftL2FloorWitness

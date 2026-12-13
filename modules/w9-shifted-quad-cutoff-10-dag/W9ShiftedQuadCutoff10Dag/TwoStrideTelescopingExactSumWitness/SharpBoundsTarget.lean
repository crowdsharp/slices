import W9ShiftedQuadCutoff10Dag.Specs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace W9ShiftedQuadCutoff10Dag.TwoStrideTelescopingExactSumWitness

theorem two_stride_tele_ok : Specs.TwoStrideTelescopingExactSumWitnessSpec := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => norm_num [Finset.Icc_self]
  | succ M hM ih =>
    have hsplit : Finset.Icc 11 (M + 1) = insert (M + 1) (Finset.Icc 11 M) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnew : M + 1 ∉ Finset.Icc 11 M := by simp [Finset.mem_Icc]
    rw [hsplit, Finset.sum_insert hnew, ih]
    simp only [Nat.cast_add, Nat.cast_one]
    rw [show (M : ℝ) + 1 + 1 = (M : ℝ) + 2 by ring]
    abel

#print axioms two_stride_tele_ok
end W9ShiftedQuadCutoff10Dag.TwoStrideTelescopingExactSumWitness

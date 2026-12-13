import W9ShiftedQuadCutoff8Dag.Specs
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace W9ShiftedQuadCutoff8Dag.TwoStrideTelescopingExactSumWitness


theorem two_stride_tele_ok : W9ShiftedQuadCutoff8Dag.Specs.TwoStrideTelescopingExactSumWitnessSpec := by
  intro M hM
  induction M, hM using Nat.le_induction with
  | base => norm_num [Finset.Icc_self]
  | succ M hM ih =>
    have hi : insert (M + 1) (Finset.Icc 9 M) = Finset.Icc 9 (M + 1) := by
      ext m
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnew : M + 1 ∉ Finset.Icc 9 M := fun h => Nat.not_succ_le_self M (Finset.mem_Icc.mp h).2
    rw [← hi, Finset.sum_insert hnew, ih]
    simp only [Nat.cast_succ]
    ring

end W9ShiftedQuadCutoff8Dag.TwoStrideTelescopingExactSumWitness

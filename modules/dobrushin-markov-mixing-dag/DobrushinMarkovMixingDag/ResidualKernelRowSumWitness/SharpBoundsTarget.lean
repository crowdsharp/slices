import DobrushinMarkovMixingDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace DobrushinMarkovMixingDag.ResidualKernelRowSumWitness


theorem residual_row_sum_ok : DobrushinMarkovMixingDag.Specs.ResidualKernelRowSumWitnessSpec := by
  intro n P π ε hdom hrows hπ
  refine ⟨fun i j => sub_nonneg.mpr (hdom i j), fun i => ?_⟩
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hrows i, hπ, mul_one]

end DobrushinMarkovMixingDag.ResidualKernelRowSumWitness

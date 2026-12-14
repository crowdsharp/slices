import LittlewoodDiophantineDag.Specs
import Mathlib.NumberTheory.DiophantineApproximation.Basic

open scoped Classical

namespace LittlewoodDiophantineDag.DirichletOneDimApproximationWitness


theorem dirichlet_1d_approx_ok : LittlewoodDiophantineDag.Specs.DirichletOneDimApproximationWitnessSpec := by

  intro α Q hQ
  obtain ⟨n,hn,hnQ,herr⟩ := Real.exists_nat_abs_mul_sub_round_le α (n := Q) (by omega)
  refine ⟨n, round ((n : ℝ)*α), by omega, hnQ, herr.trans ?_⟩
  have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (by omega : 0 < Q)
  exact one_div_le_one_div_of_le hQr (le_add_of_nonneg_right zero_le_one)


end LittlewoodDiophantineDag.DirichletOneDimApproximationWitness

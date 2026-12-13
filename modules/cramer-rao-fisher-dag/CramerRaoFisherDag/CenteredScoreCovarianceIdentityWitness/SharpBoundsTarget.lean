import CramerRaoFisherDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace CramerRaoFisherDag.CenteredScoreCovarianceIdentityWitness


theorem centered_score_cov_ok : CramerRaoFisherDag.Specs.CenteredScoreCovarianceIdentityWitnessSpec := by
  intro Ω _ dp T μ h
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h, mul_zero, sub_zero]

end CramerRaoFisherDag.CenteredScoreCovarianceIdentityWitness

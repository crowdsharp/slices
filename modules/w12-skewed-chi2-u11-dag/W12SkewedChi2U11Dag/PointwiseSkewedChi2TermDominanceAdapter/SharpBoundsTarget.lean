import W12SkewedChi2U11Dag.Specs
import Mathlib.Tactic.Ring.Basic

open scoped Classical

namespace W12SkewedChi2U11Dag.PointwiseSkewedChi2TermDominanceAdapter


theorem skewed_chi2_term_ok : W12SkewedChi2U11Dag.Specs.PointwiseSkewedChi2TermDominanceAdapterSpec := by
  intro p q h
  convert mul_le_mul_of_nonneg_left h (sq_nonneg (p - q)) using 1 <;>
    simp only [div_eq_mul_inv] <;> ring1

end W12SkewedChi2U11Dag.PointwiseSkewedChi2TermDominanceAdapter

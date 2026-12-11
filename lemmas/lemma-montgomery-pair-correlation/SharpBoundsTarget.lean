/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-montgomery-pair-correlation/ -/

import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace CrowdSharp.Lemmas

/-- Diagonal lower/equality term of a Dirichlet polynomial L² integral on [0, T] (exact when N = 1). -/
def dirichlet_poly_diagonal_spec : Prop :=
  ∀ (T : ℝ) (a : ℂ), 0 < T →
    (∫ t in Set.Icc (0 : ℝ) T, ‖a * ((1 : ℂ) ^ (-Complex.I * (t : ℂ)))‖ ^ 2) = T * ‖a‖ ^ 2

theorem target_lemma : dirichlet_poly_diagonal_spec := by
  intro T a hT
  simp [Complex.one_cpow, MeasureTheory.integral_const, MeasureTheory.measureReal_def,
    MeasureTheory.Measure.restrict_apply MeasurableSet.univ, Real.volume_Icc,
    ENNReal.toReal_ofReal hT.le, smul_eq_mul]

#print axioms target_lemma

end CrowdSharp.Lemmas

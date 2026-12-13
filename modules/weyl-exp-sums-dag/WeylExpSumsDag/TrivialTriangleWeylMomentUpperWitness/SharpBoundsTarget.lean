import WeylExpSumsDag.Specs
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace WeylExpSumsDag.TrivialTriangleWeylMomentUpperWitness


theorem trivial_weyl_moment_ok : WeylExpSumsDag.Specs.TrivialTriangleWeylMomentUpperWitnessSpec := by
  intro k N _ _
  unfold Specs.weylMonomialMoment
  let f : ℝ → ℝ := fun α =>
    ‖(Finset.Icc 1 N).sum (fun n => Complex.exp (2 * Real.pi * Complex.I *
      (α * ((n ^ k : ℕ) : ℝ))))‖ ^ (k * (k + 1))
  have hvol : MeasureTheory.volume (Set.Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
  have hconst (α : ℝ) (_ : α ∈ Set.Icc (0 : ℝ) 1) : ‖f α‖ ≤ (N : ℝ) ^ (k * (k + 1)) := by
    dsimp [f]
    rw [abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    apply pow_le_pow_left₀ (norm_nonneg _)
    calc
      _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖Complex.exp (2 * Real.pi * Complex.I *
           (α * ((n ^ k : ℕ) : ℝ)))‖ := norm_sum_le _ _
      _ = (N : ℝ) := by
        have hu (n : ℕ) :
            ‖Complex.exp (2 * Real.pi * Complex.I * (α * ((n ^ k : ℕ) : ℝ)))‖ = 1 := by
          rw [show (2 * (Real.pi : ℂ) * Complex.I * (α * ((n ^ k : ℕ) : ℝ))) =
            ((2 * Real.pi * (α * ((n ^ k : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I by
              push_cast
              ring]
          exact Complex.norm_exp_ofReal_mul_I _
        simp_rw [hu]
        simp
  have hbound := MeasureTheory.norm_setIntegral_le_of_norm_le_const
    (μ := MeasureTheory.volume) (by rw [hvol]; exact ENNReal.one_lt_top) hconst
  change (∫ α in Set.Icc (0 : ℝ) 1, f α) ≤ _
  exact (le_abs_self _).trans (by
    simpa [Real.norm_eq_abs, MeasureTheory.measureReal_def, hvol] using hbound)

end WeylExpSumsDag.TrivialTriangleWeylMomentUpperWitness

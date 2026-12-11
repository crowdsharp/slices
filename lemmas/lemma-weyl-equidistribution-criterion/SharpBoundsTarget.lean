/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-weyl-equidistribution-criterion/ -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Trivial norm bound for the Weyl average: |(1/N) ∑_{n=1}^N e(h x_n)| ≤ 1 for all N ≥ 1. -/
def weyl_average_bound_spec : Prop :=
  ∀ (x : ℕ → ℝ) (h : ℤ) (N : ℕ), 1 ≤ N →
    ‖(1 / (N : ℂ)) * ∑ n ∈ Finset.Icc 1 N,
      Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (x n : ℂ))‖ ≤ 1

theorem target_lemma : weyl_average_bound_spec := by
  intro x h N hN
  have hunit (n : ℕ) :
      ‖Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (x n : ℂ))‖ = 1 := by
    rw [Complex.norm_exp]
    convert Real.exp_zero using 1
    simp [Complex.mul_re, Complex.mul_im]
  have hc : (Finset.Icc 1 N).card = N := by simp
  have hs : ‖∑ n ∈ Finset.Icc 1 N,
        Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (x n : ℂ))‖ ≤ (N : ℝ) := by
    refine (norm_sum_le _ _).trans ?_
    simp only [hunit, Finset.sum_const, nsmul_eq_mul, mul_one, hc, le_refl]
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  rw [norm_mul, norm_div, norm_one, Complex.norm_natCast, one_div, ← div_eq_inv_mul]
  exact (div_le_iff₀ hn).2 (by simpa only [one_mul] using hs)

#print axioms target_lemma

end CrowdSharp.Lemmas

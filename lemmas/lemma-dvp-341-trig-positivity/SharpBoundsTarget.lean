/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-dvp-341-trig-positivity/ -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Nonnegativity of the de la Vallée Poussin 3-4-1 trigonometric polynomial and its Dirichlet-series consequence. -/
def dvp_341_spec : Prop :=
  (∀ θ : ℝ, 0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ)) ∧
  (∀ (σ t : ℝ), 1 < σ →
    0 ≤ ∑' n : ℕ,
      (ArithmeticFunction.vonMangoldt n / ((n : ℝ) ^ σ)) *
        (3 + 4 * Real.cos (t * Real.log (n : ℝ)) + Real.cos (2 * t * Real.log (n : ℝ))))

theorem target_lemma : dvp_341_spec := by
  have h (θ : ℝ) : 0 ≤ 3 + 4 * Real.cos θ + Real.cos (2 * θ) := by
    rw [Real.cos_two_mul]
    nlinarith only [sq_nonneg (Real.cos θ + 1)]
  refine ⟨h, ?_⟩
  intro σ t hσ
  apply tsum_nonneg
  intro n
  apply mul_nonneg
  · exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · rw [show 2 * t * Real.log (n : ℝ) = 2 * (t * Real.log (n : ℝ)) by ring]
    exact h _

#print axioms target_lemma

end CrowdSharp.Lemmas

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_gauss_legendre_2point_cubic_exactness/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- 2-Point Gauss–Legendre (±1/√3, Weights 1, 1) Exactness on All Cubics (`lemma-gauss-legendre-2point-cubic-exactness`): Verifies that the 2-point Gauss–Legendre rule f(−1/√3) + f(1/√3) matches ∫_{−1}¹ f(t) dt = 2 a₀ + (2/3) a₂ identically on every cubic polynomial. -/
def lemma_gauss_legendre_2point_cubic_exactness_spec : Prop :=
  ∀ a0 a1 a2 a3 : ℝ,
    let f : ℝ → ℝ := fun t => a0 + a1 * t + a2 * t ^ 2 + a3 * t ^ 3
    f (-1 / Real.sqrt 3) + f (1 / Real.sqrt 3) = 2 * a0 + (2 / 3 : ℝ) * a2

theorem target_lemma : lemma_gauss_legendre_2point_cubic_exactness_spec := by
  intro a0 a1 a2 a3 f
  have hsq : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h : (1 / Real.sqrt 3 : ℝ) ^ 2 = 1 / 3 := by
    rw [div_pow, one_pow, hsq]
  rw [neg_div]
  dsimp only [f]
  rw [neg_sq, h]
  ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

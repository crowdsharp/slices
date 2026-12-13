/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_chebyshev_t2_t3_bounds_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_chebyshev_t2_t3_bounds_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-chebyshev-t2-t3-bounds`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-chebyshev-t2-t3-bounds/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Chebyshev Polynomial Sup-Norm Bound |T_n(cos θ)| = |cos(n θ)| ≤ 1 -/
noncomputable def lemma_chebyshev_t2_t3_bounds_spec : Prop :=
  ∀ x : ℝ, -1 ≤ x → x ≤ 1 → |2 * x ^ 2 - 1| ≤ 1 ∧ |4 * x ^ 3 - 3 * x| ≤ 1

theorem target_lemma : lemma_chebyshev_t2_t3_bounds_spec := by
  intro x hx₀ hx₁
  constructor
  · have hsq : x ^ 2 ≤ 1 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hx₁) (by linarith : 0 ≤ 1+x)]
    exact abs_le.mpr ⟨by linarith [sq_nonneg x], by linarith⟩
  · have hlo := mul_nonneg (show 0 ≤ x+1 by linarith) (sq_nonneg (2*x-1))
    have hup := mul_nonneg (sub_nonneg.mpr hx₁) (sq_nonneg (2*x+1))
    exact abs_le.mpr ⟨by nlinarith only [hlo], by nlinarith only [hup]⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

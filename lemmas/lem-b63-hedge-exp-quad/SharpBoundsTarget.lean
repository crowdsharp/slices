/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lem_b63_hedge_exp_quad/ -/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.Deriv.Pow

namespace CrowdSharp.Lemmas

/-- Hedge Potential Quadratic Upper Bound: exp(-x) ≤ 1 - x + x²/2 (x ≥ 0) -/
noncomputable def lem_b63_hedge_exp_quad_spec : Prop :=
  ∀ x : ℝ, 0 ≤ x → Real.exp (-x) ≤ 1 - x + x ^ 2 / 2

theorem target_lemma : lem_b63_hedge_exp_quad_spec := by
  intro x hx
  let f (t : ℝ) := 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hf (t : ℝ) : HasDerivAt f (-1 + 2 * t / 2 - Real.exp (-t) * (-1)) t := by
    have hp := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
      (((hasDerivAt_id t).pow 2).div_const 2)
    have he := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
    convert hp.sub he using 1 <;> first | rfl | simp [pow_one]
  have hm : Monotone f := by
    apply monotone_of_deriv_nonneg (fun t => (hf t).differentiableAt)
    intro t
    rw [(hf t).deriv]
    linarith only [Real.add_one_le_exp (-t)]
  have h := hm hx
  norm_num [f] at h
  linarith only [h]

#print axioms target_lemma

end CrowdSharp.Lemmas

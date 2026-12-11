/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/on/b63-online-hedge-regret-const/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Hedge / Multiplicative Weights potential bound: `exp(-x) ≤ 1 - x + C * x^2` for all `x ≥ 0` (`C = 1/2`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ x : ℝ, 0 ≤ x → Real.exp (-x) ≤ 1 - x + C * x ^ 2

private theorem expQuad : ∀ x : ℝ, 0 ≤ x → Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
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

theorem target_bound : target_pred (1/2) := by
  refine ⟨by norm_num, ?_⟩
  intro x hx
  convert expQuad x hx using 1 <;> ring

#print axioms target_bound

end SharpBounds

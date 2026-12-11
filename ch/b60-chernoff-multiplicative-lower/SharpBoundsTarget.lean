import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Multiplicative Chernoff lower-tail bound: `(1 - δ) * log (1 - δ) + δ ≥ C * δ^2` on `[0, 1)` (`C = 1/2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ δ : ℝ, 0 ≤ δ → δ < 1 →
    C * δ ^ 2 ≤ (1 - δ) * Real.log (1 - δ) + δ

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (1/2 : ℝ) := by
  intro δ hδ hδ'
  let f : ℝ → ℝ := fun x => (1-x) * Real.log (1-x) + x - 1/2*x^2
  have hd (x : ℝ) (hx : x < 1) : HasDerivAt f (-Real.log (1-x)-x) x := by
    have hn : 1 - x ≠ 0 := by linarith
    have harg := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have hlog := (Real.hasDerivAt_log hn).comp x harg
    convert (((harg.mul hlog).add (hasDerivAt_id x)).sub
      ((((hasDerivAt_id x).pow 2).const_mul (1/2 : ℝ)))) using 1 <;>
      (try funext t) <;> dsimp [f, Function.comp_def, id] <;> field_simp <;> ring
  have hm : MonotoneOn f (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico _ _)
    · intro x hx
      exact (hd x hx.2).continuousAt.continuousWithinAt
    · intro x hx
      exact (hd x (interior_subset hx).2).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x < 1 := (interior_subset hx).2
      rw [(hd x hx').deriv]
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 - x by linarith)]
  have h := hm (show (0 : ℝ) ∈ Set.Ico 0 1 by norm_num) ⟨hδ,hδ'⟩ hδ
  dsimp [f] at h
  norm_num at h
  linarith

end SharpBounds

#print axioms SharpBounds.target_bound

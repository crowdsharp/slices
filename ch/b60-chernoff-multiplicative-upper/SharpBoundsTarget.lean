import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Multiplicative Chernoff exponent bound: `(1 + δ) * log (1 + δ) - δ ≥ C * δ^2 / (2 + δ)` for all `δ ≥ 0` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ δ : ℝ, 0 ≤ δ →
    C * δ ^ 2 / (2 + δ) ≤ (1 + δ) * Real.log (1 + δ) - δ

end SharpBounds

namespace SharpBounds

private theorem monotone_nonneg_derivative {f d : ℝ → ℝ}
    (hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt f (d x) x)
    (hn : ∀ x : ℝ, 0 ≤ x → 0 ≤ d x) : MonotoneOn f (Set.Ici 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · intro x hx
    exact (hd x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [(hd x (interior_subset hx)).deriv]
    exact hn x (interior_subset hx)

private theorem log_symmetric_lower (x : ℝ) (hx : 0 ≤ x) :
    2*x/(2+x) ≤ Real.log (1+x) := by
  let f : ℝ → ℝ := fun u => Real.log (1+u) - 2*u/(2+u)
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotone_nonneg_derivative (d := fun u => u^2/((1+u)*(2+u)^2))
    · intro u hu
      have hn : 1 + u ≠ 0 := by positivity
      have hn' : 2 + u ≠ 0 := by positivity
      have harg := (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)
      have hlog := (Real.hasDerivAt_log hn).comp u harg
      have hdiv := ((hasDerivAt_id u).const_mul (2 : ℝ)).div
        ((hasDerivAt_const u (2 : ℝ)).add (hasDerivAt_id u)) hn'
      convert hlog.sub hdiv using 1 <;>
        (try funext t) <;> dsimp [f, Function.comp_def, id] <;> field_simp <;> ring
    · intro u hu
      positivity
  have h := hm (show (0:ℝ) ∈ Set.Ici 0 by norm_num) (show x ∈ Set.Ici 0 from hx) hx
  dsimp [f] at h
  norm_num at h
  linarith

theorem target_bound : target_pred (1 : ℝ) := by
  intro x hx
  let f : ℝ → ℝ := fun u => (1+u)*Real.log (1+u) - u - u^2/(2+u)
  have hm : MonotoneOn f (Set.Ici 0) := by
    apply monotone_nonneg_derivative (d := fun u =>
      Real.log (1+u) - 2*u/(2+u) + u^2/(2+u)^2)
    · intro u hu
      have hn : 1 + u ≠ 0 := by positivity
      have hn' : 2 + u ≠ 0 := by positivity
      have harg := (hasDerivAt_const u (1 : ℝ)).add (hasDerivAt_id u)
      have hlog := (Real.hasDerivAt_log hn).comp u harg
      have hdiv := ((hasDerivAt_id u).pow 2).div
        ((hasDerivAt_const u (2 : ℝ)).add (hasDerivAt_id u)) hn'
      convert ((harg.mul hlog).sub (hasDerivAt_id u)).sub hdiv using 1 <;>
        (try funext t) <;> dsimp [f, Function.comp_def, id] <;> field_simp <;> ring
    · intro u hu
      exact add_nonneg (sub_nonneg.mpr (log_symmetric_lower u hu)) (by positivity)
  have h := hm (show (0:ℝ) ∈ Set.Ici 0 by norm_num) (show x ∈ Set.Ici 0 from hx) hx
  dsimp [f] at h
  norm_num at h ⊢
  linarith

end SharpBounds

#print axioms SharpBounds.target_bound

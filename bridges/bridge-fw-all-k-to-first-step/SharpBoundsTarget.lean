/- CrowdSharp V8.88.0 — Locked Parametric Transfer Bridge Specification
   Bridge:   bridge-fw-all-k-to-first-step (fw-all-k-rate-numerator -> fw-first-step-curvature-factor)
   Formula:  C_step1 = u / 3  (2 -> 2/3)
   Toolchain: leanprover/lean4:v4.36.0 (--trust=0, zero sorry)
-/
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Locked transfer bridge predicate connecting `fw-all-k-rate-numerator` to `fw-first-step-curvature-factor`. -/
def target_bound : Prop :=
  ∀ (u : ℝ),
    (∀ (C_f : ℝ) (h : ℕ → ℝ),
      0 ≤ C_f →
      (∀ t : ℕ, h (t + 1) ≤ (1 - (2 : ℝ) / ((t : ℝ) + 2)) * h t + (2 * C_f) / (((t : ℝ) + 2) ^ 2)) →
      ∀ k : ℕ, 1 ≤ k → h k ≤ (u * C_f) / ((k : ℝ) + 2)) →
    (∀ (f0 f1 f_star gap C_f : ℝ),
      0 ≤ C_f → gap ≤ f_star - f0 → f1 ≤ f0 + gap + (1 / 2 : ℝ) * C_f →
      f1 - f_star ≤ (u / 3) * C_f)

theorem target_bridge : target_bound := by
  intro u hu f0 f1 fs gap C hC hg hf
  let h : ℕ → ℝ := fun t => if t = 1 then 1/2 else 0
  have hrec t : h (t+1) ≤ (1 - 2 / ((t:ℝ)+2))*h t + 2 / (((t:ℝ)+2)^2) := by
    by_cases ht : t = 0
    · subst t
      norm_num [h]
    have ht1 : t+1 ≠ 1 := by omega
    have hnonneg : 0 ≤ h t := by
      dsimp [h]
      split <;> norm_num
    have hden : (2:ℝ) ≤ (t:ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) t]
    have hcoef : 0 ≤ 1 - 2 / ((t:ℝ)+2) := by
      apply sub_nonneg.mpr
      exact (div_le_iff₀ (by positivity)).2 (by linarith)
    have hsum : 0 ≤ (1 - 2 / ((t:ℝ)+2))*h t + 2 / (((t:ℝ)+2)^2) :=
      add_nonneg (mul_nonneg hcoef hnonneg) (by positivity)
    simpa [h,ht1,ht] using hsum
  have hh := hu 1 h (by norm_num) (by simpa using hrec) 1 (by decide)
  have hu' : (1/2:ℝ) ≤ u/3 := by norm_num [h] at hh ⊢; exact hh
  exact (show f1-fs ≤ (1/2)*C by linarith).trans (mul_le_mul_of_nonneg_right hu' hC)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bridge

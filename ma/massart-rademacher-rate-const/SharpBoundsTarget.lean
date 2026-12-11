import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Massart Finite-Class Squared Rademacher Constant C · (ln N) R² (`massart-rademacher-rate-const`):
    Sharp prefactor C = 2 in Massart's finite-class Rademacher complexity bound. -/
def MassartRademacherRateConstBound (C : ℝ) : Prop :=
  ∀ (N : ℕ) (R μ : ℝ),
    2 ≤ N → 0 ≤ R → 0 ≤ μ →
    (∀ s : ℝ, 0 < s → μ ≤ (Real.log (N : ℝ)) / s + (s * (R ^ 2)) / 2) →
    μ ^ 2 ≤ C * Real.log (N : ℝ) * (R ^ 2)

end SharpBounds

namespace SharpBounds
private theorem rate {N : ℕ} {R u : ℝ} (hn : 2≤N) (hr : 0≤R)
    (h : ∀ s : ℝ, 0<s → u≤Real.log (N:ℝ)/s+s*R^2/2) :
    u≤Real.sqrt (2*Real.log (N:ℝ))*R := by
  have hl : 0<Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1<N by omega))
  rcases hr.eq_or_lt with hz | hr
  · subst R
    simp only [mul_zero]
    by_contra! hu
    have he := h (2*Real.log N/u) (div_pos (by linarith) hu)
    have hi : Real.log (N:ℝ)/(2*Real.log N/u)=u/2 := by
      field_simp [hl.ne',hu.ne']
      <;> ring
    rw [hi] at he
    linarith
  · let a := Real.sqrt (2*Real.log (N:ℝ))
    have ha : 0<a := Real.sqrt_pos.2 (by linarith)
    have hsq : a^2=2*Real.log (N:ℝ) := Real.sq_sqrt (by linarith)
    have hh := h (a/R) (div_pos ha hr)
    change u≤a*R
    refine hh.trans_eq ?_
    rw [show Real.log (N:ℝ)=a^2/2 by linarith only [hsq]]
    field_simp [ha.ne',hr.ne']
    <;> ring

theorem target_bound : MassartRademacherRateConstBound (2) := by
  intro N R u hn hr hu h
  have he := pow_le_pow_left₀ hu (rate hn hr h) 2
  have hl : 0≤Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤N by omega))
  simpa only [mul_pow,Real.sq_sqrt (mul_nonneg (by norm_num : (0:ℝ)≤2) hl)] using he
end SharpBounds

#print axioms SharpBounds.target_bound

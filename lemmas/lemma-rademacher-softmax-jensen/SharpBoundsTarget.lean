import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Finite-Maximum Log-Sum-Exp Sub-Gaussian Optimization Lemma (`lemma-rademacher-softmax-jensen`): Standalone Fenchel/AM-GM tuning step picking s = √(2 ln N)/R to collapse (ln N)/s + s R²/2 to √(2 ln N) R. -/
def lemma_rademacher_softmax_jensen_spec : Prop :=
  ∀ (N : ℕ) (R μ : ℝ),
    2 ≤ N → 0 ≤ R →
    (∀ s : ℝ, 0 < s → μ ≤ (Real.log (N : ℝ)) / s + (s * (R ^ 2)) / 2) →
    μ ≤ Real.sqrt (2 * Real.log (N : ℝ)) * R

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

theorem target_lemma : lemma_rademacher_softmax_jensen_spec := by
  exact fun _ _ _ => rate

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

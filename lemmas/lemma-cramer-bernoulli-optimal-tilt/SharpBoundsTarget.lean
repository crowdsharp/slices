import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_cramer_bernoulli_optimal_tilt/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Exact Bernoulli Cramér–Chernoff Optimal Exponential Tilt Identity (`lemma-cramer-bernoulli-optimal-tilt`): Substituting exp(t*) = a(1 − p) / (p(1 − a)) collapses 1 − p + p exp(t*) to (1 − p)/(1 − a), yielding exact binary KL rate exp(−D(a ‖ p)). -/
def lemma_cramer_bernoulli_optimal_tilt_spec : Prop :=
  ∀ (p a : ℝ),
    0 < p → p ≤ a → a < 1 →
    let t := Real.log ((a * (1 - p)) / (p * (1 - a)))
    0 ≤ t ∧
    Real.exp (-t * a) * (1 - p + p * Real.exp t) =
      Real.exp (-(a * Real.log (a / p) + (1 - a) * Real.log ((1 - a) / (1 - p))))

private theorem bernoulliTilt (p a : ℝ) (hp : 0 < p) (hpa : p ≤ a) (ha : a < 1) :
    let t := Real.log ((a * (1 - p)) / (p * (1 - a)))
    0 ≤ t ∧
    Real.exp (-t * a) * (1 - p + p * Real.exp t) =
      Real.exp (-(a * Real.log (a / p) + (1 - a) * Real.log ((1 - a) / (1 - p)))) := by
  let R := a * (1 - p) / (p * (1 - a))
  let Q := (1 - a) / (1 - p)
  have ha0 := hp.trans_le hpa
  have ha1 : 0 < 1 - a := sub_pos.mpr ha
  have hp1 : 0 < 1 - p := sub_pos.mpr (hpa.trans_lt ha)
  have hR : 0 < R := div_pos (mul_pos ha0 hp1) (mul_pos hp ha1)
  have hQ : 0 < Q := div_pos ha1 hp1
  have hR1 : 1 ≤ R := by
    apply (le_div_iff₀ (mul_pos hp ha1)).mpr
    linarith only [hpa]
  change 0 ≤ Real.log R ∧ _
  refine ⟨Real.log_nonneg hR1, ?_⟩
  have hfactor : 1 - p + p * R = 1 / Q := by
    dsimp only [R, Q]
    field_simp [hp.ne', ha1.ne', hp1.ne'] <;> ring
  have hratio : R = (a / p) / Q := by
    dsimp only [R, Q]
    field_simp [hp.ne', ha1.ne', hp1.ne'] <;> ring
  have hlogR : Real.log R = Real.log (a / p) - Real.log Q := by
    rw [hratio, Real.log_div (div_pos ha0 hp).ne' hQ.ne']
  have hinv : Real.log (1 / Q) = -Real.log Q := by
    rw [Real.log_div one_ne_zero hQ.ne', Real.log_one, zero_sub]
  change Real.exp (-Real.log R * a) * (1 - p + p * Real.exp (Real.log R)) = _
  rw [Real.exp_log hR, hfactor, ← Real.exp_log (one_div_pos.mpr hQ), ← Real.exp_add, hinv, hlogR]
  congr 1
  change -(Real.log (a / p) - Real.log Q) * a - Real.log Q =
    -(a * Real.log (a / p) + (1 - a) * Real.log Q)
  ring

theorem target_lemma : lemma_cramer_bernoulli_optimal_tilt_spec := by
  exact bernoulliTilt

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

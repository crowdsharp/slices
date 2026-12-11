import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_multiplicative_chernoff_delta_log_floor/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Multiplicative Chernoff Exponent Inequality (1 + δ) ln(1 + δ) − δ ≥ δ² / (2 + 2δ/3) ≥ δ²/3 on [0, 1] (`lemma-multiplicative-chernoff-delta-log-floor`): Establishes the workhorse CS multiplicative Chernoff inequality Pr[X ≥ (1+δ)μ] ≤ exp(−δ² μ / 3) for δ ∈ [0, 1]. -/
def lemma_multiplicative_chernoff_delta_log_floor_spec : Prop :=
  ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
    (1 / 3 : ℝ) * (δ ^ 2) ≤ (1 + δ) * Real.log (1 + δ) - δ

theorem target_lemma : lemma_multiplicative_chernoff_delta_log_floor_spec := by
  intro δ hδ hδ1
  have hd : 0 < δ + 2 := by linarith only [hδ]
  have hlog := (div_le_iff₀ hd).mp (Real.le_log_one_add_of_nonneg hδ)
  have hrate : δ ^ 2 / (δ + 2) ≤ (1 + δ) * Real.log (1 + δ) - δ := by
    apply (div_le_iff₀ hd).mpr
    have ht := mul_le_mul_of_nonneg_left hlog (by linarith only [hδ] : 0 ≤ 1 + δ)
    linarith only [ht]
  have hfrac : δ ^ 2 / 3 ≤ δ ^ 2 / (δ + 2) :=
    div_le_div_of_nonneg_left (sq_nonneg δ) hd (by linarith only [hδ1])
  linarith only [hfrac.trans hrate]

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

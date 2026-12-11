/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_b82_kelly_log_optimality/ -/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Kelly–Breiman Asymptotic Log-Growth Optimality: Maximizes long-run compound growth rate in repeated wagers. -/
noncomputable def lemma_b82_kelly_log_optimality_spec : Prop :=
  ∀ (p f : ℝ), 0 < p → p < 1 → -1 < f → f < 1 → let f_star := 2 * p - 1; p * Real.log (1 + f) + (1 - p) * Real.log (1 - f) ≤ p * Real.log (1 + f_star) + (1 - p) * Real.log (1 - f_star)

private theorem odds (p f : ℝ) (hp : 0 < p) (hp' : p<1) (ha : -1<f) (hb : f<1) :
    p*Real.log (1+f)+(1-p)*Real.log (1-f) ≤
      p*Real.log (2*p)+(1-p)*Real.log (2*(1-p)) := by
  have h₁ : 0<p := by linarith
  have h₂ : 0<1-p := by linarith
  have h₃ : 0<1+f := by linarith
  have h₄ : 0<1-f := by linarith
  have h₅ : 0<2*p := by positivity
  have h₆ : 0<2*(1-p) := by positivity
  have a := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos h₃ h₅)) h₁.le
  have b := mul_le_mul_of_nonneg_left
    (Real.log_le_sub_one_of_pos (div_pos h₄ h₆)) h₂.le
  rw [Real.log_div h₃.ne' h₅.ne'] at a
  rw [Real.log_div h₄.ne' h₆.ne'] at b
  have he : p*((1+f)/(2*p)-1)+(1-p)*((1-f)/(2*(1-p))-1)=0 := by
    field_simp [h₁.ne',h₂.ne']
    ring
  linarith only [a,b,he]

theorem target_lemma : lemma_b82_kelly_log_optimality_spec := by
  intro p f hp hp1 hf hf1
  dsimp only
  have h := odds p f hp hp1 hf hf1
  have h₁ : 1 + (2*p-1) = 2*p := by ring
  have h₂ : 1 - (2*p-1) = 2*(1-p) := by ring
  simpa only [h₁,h₂] using h

#print axioms target_lemma

end CrowdSharp.Lemmas

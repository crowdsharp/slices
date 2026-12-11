/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_kelly_even_odds_closed_form_fraction/ -/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Kelly Even-Odds Binary Bet Exact Growth Maximization (max_{f ∈ [0,1)} (p ln(1 + f) + (1 − p) ln(1 − f)) Attained at f* = 2p − 1) (`lemma-kelly-even-odds-closed-form-fraction`): Writing (1 + f)/(2p) and (1 − f)/(2(1 − p)), their p-weighted expectation equals p·(1+f)/(2p) + (1−p)·(1−f)/(2(1−p)) = (1+f)/2 + (1−f)/2 = 1, so Gibbs/Jensen immediately proves global maximization at f* = 2p − 1! -/
def lemma_kelly_even_odds_closed_form_fraction_spec : Prop :=
  ∀ (p f : ℝ),
    (1 / 2 : ℝ) ≤ p → p < 1 → -1 < f → f < 1 →
    p * Real.log (1 + f) + (1 - p) * Real.log (1 - f) ≤
      p * Real.log (2 * p) + (1 - p) * Real.log (2 * (1 - p))

private theorem odds (p f : ℝ) (hp : (1/2:ℝ)≤p) (hp' : p<1) (ha : -1<f) (hb : f<1) :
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

theorem target_lemma : lemma_kelly_even_odds_closed_form_fraction_spec := odds

#print axioms target_lemma

end CrowdSharp.Lemmas

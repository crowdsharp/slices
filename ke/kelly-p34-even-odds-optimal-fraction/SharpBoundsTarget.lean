/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.KellyP34EvenOddsOptimalFractionBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : KellyP34EvenOddsOptimalFractionBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ke/kelly-p34-even-odds-optimal-fraction/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Exact Log-Optimal Kelly Betting Fraction on a p = 3/4 Even-Odds Coin (argmax_f ((3/4) ln(1+f) + (1/4) ln(1−f)) = C = 1/2) (`kelly-p34-even-odds-optimal-fraction`):
    Exact unique maximizer C = 1/2 of expected log-growth (3/4)*ln(1+f) + (1/4)*ln(1-f). -/
def KellyP34EvenOddsOptimalFractionBound (C : ℝ) : Prop :=
  C ≤ (1 / 2 : ℝ) ∧
  ∃ f_star : ℝ, -1 < f_star ∧ f_star < 1 ∧ C ≤ f_star ∧
    ∀ f : ℝ, -1 < f → f < 1 →
      (3 / 4 : ℝ) * Real.log (1 + f) + (1 / 4 : ℝ) * Real.log (1 - f) ≤
        (3 / 4 : ℝ) * Real.log (1 + f_star) + (1 / 4 : ℝ) * Real.log (1 - f_star)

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

theorem target_bound : KellyP34EvenOddsOptimalFractionBound (1/2) := by
  refine ⟨by norm_num,1/2,by norm_num,by norm_num,le_rfl,?_⟩
  intro f hf₁ hf₂
  have h := odds (3/4) f (by norm_num) (by norm_num) hf₁ hf₂
  norm_num at h ⊢
  exact h

theorem coefficient_ceiling (C : ℝ) (h : KellyP34EvenOddsOptimalFractionBound C) : C ≤ 1/2 := h.1

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds

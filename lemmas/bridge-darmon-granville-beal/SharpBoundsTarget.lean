/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-darmon-granville-beal/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Lemmas

/-- Hyperbolic exponent criterion: every Beal triple (p, q, r ≥ 3) with at least one ≥ 4 satisfies 1/p + 1/q + 1/r < 1. -/
def bridge_beal_hyperbolic_spec : Prop :=
  ∀ (p q r : ℕ), 3 ≤ p → 3 ≤ q → 4 ≤ r →
    (1 : ℝ) / (p : ℝ) + (1 : ℝ) / (q : ℝ) + (1 : ℝ) / (r : ℝ) < 1

theorem target_lemma : bridge_beal_hyperbolic_spec := by
  intro p q r hp hq hr
  have h₁ := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) (show (3 : ℝ) ≤ p by exact_mod_cast hp)
  have h₂ := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) (show (3 : ℝ) ≤ q by exact_mod_cast hq)
  have h₃ := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4) (show (4 : ℝ) ≤ r by exact_mod_cast hr)
  linarith only [h₁, h₂, h₃]

#print axioms target_lemma

end CrowdSharp.Lemmas

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b87_toda_valiant_vazirani_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b87_toda_valiant_vazirani_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b87-toda-valiant-vazirani`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b87-toda-valiant-vazirani/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Toda's Theorem via Valiant–Vazirani Unique-SAT Isolation: Shows a single counting oracle dominates the entire Polynomial Hierarchy. -/
noncomputable def lemma_b87_toda_valiant_vazirani_spec : Prop :=
  ∀ (n : ℕ), 1 ≤ n → 0 < (1 : ℝ) / (8 * (n : ℝ)) ∧ (1 : ℝ) / (8 * (n : ℝ)) ≤ (1 : ℝ) / 8

theorem target_lemma : lemma_b87_toda_valiant_vazirani_spec := by
  intro n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨by positivity, ?_⟩
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

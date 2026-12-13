import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w7_robbins_gap_bounds_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w7_robbins_gap_bounds_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w7-robbins-gap-bounds`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w7-robbins-gap-bounds/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Robbins Upper vs Lower Exponent Gap 1/(12n+1) < 1/(12n). -/
noncomputable def lemma_w7_robbins_gap_bounds_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → (1 : ℝ) / (12 * (n : ℝ) + 1) < (1 : ℝ) / (12 * (n : ℝ))

theorem target_lemma : lemma_w7_robbins_gap_bounds_spec := by
  intro n hn
  have h : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lem_b71_joukowsky_amgm_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lem_b71_joukowsky_amgm_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lem-b71-joukowsky-amgm`) OR PR to https://github.com/crowdsharp/slices under lemmas/lem-b71-joukowsky-amgm/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Joukowsky AM-GM Core: x + 1/x ≥ 2 for All x > 0 -/
noncomputable def lem_b71_joukowsky_amgm_spec : Prop :=
  ∀ x : ℝ, 0 < x → 2 ≤ x + 1 / x

theorem target_lemma : lem_b71_joukowsky_amgm_spec := by
  intro x hx
  have h : 2-x ≤ 1/x := (le_div_iff₀ hx).2 (by nlinarith [sq_nonneg (x-1)])
  linarith only [h]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

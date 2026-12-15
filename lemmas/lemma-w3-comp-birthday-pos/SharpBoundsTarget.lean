import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w3_comp_birthday_pos_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w3_comp_birthday_pos_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w3-comp-birthday-pos`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w3-comp-birthday-pos/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Positivity of Birthday Collision Threshold √(2M ln 2) > 0 for M ≥ 1. -/
noncomputable def lemma_w3_comp_birthday_pos_spec : Prop :=
  ∀ M : ℕ, 1 ≤ M → 0 < Real.sqrt (2 * (M : ℝ) * Real.log 2)

theorem target_lemma : lemma_w3_comp_birthday_pos_spec := by
  intro M h
  have hm : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  exact Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) hm) (Real.log_pos (by norm_num)))

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

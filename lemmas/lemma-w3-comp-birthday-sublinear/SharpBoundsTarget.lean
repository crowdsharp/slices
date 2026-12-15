import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w3_comp_birthday_sublinear_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w3_comp_birthday_sublinear_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w3-comp-birthday-sublinear`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w3-comp-birthday-sublinear/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Birthday Collision Beats Brute Force: √(2M ln 2) < M for M ≥ 2. -/
noncomputable def lemma_w3_comp_birthday_sublinear_spec : Prop :=
  ∀ M : ℕ, 2 ≤ M → Real.sqrt (2 * (M : ℝ) * Real.log 2) < (M : ℝ)

theorem target_lemma : lemma_w3_comp_birthday_sublinear_spec := by
  intro M h
  have hm : (2 : ℝ) ≤ M := by exact_mod_cast h
  have hmpos : (0 : ℝ) < M := by linarith only [hm]
  have hlog : Real.log 2 < 1 := by
    have hbound := Real.log_lt_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)) (by norm_num)
    linarith only [hbound]
  apply (Real.sqrt_lt' hmpos).mpr
  have hs := mul_lt_mul_of_pos_left hlog (show 0 < 2*(M : ℝ) by linarith only [hm])
  nlinarith only [hs, mul_nonneg (sub_nonneg.mpr hm) hmpos.le]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

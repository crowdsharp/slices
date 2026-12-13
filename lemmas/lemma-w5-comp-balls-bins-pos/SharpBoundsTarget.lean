import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w5_comp_balls_bins_pos_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w5_comp_balls_bins_pos_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w5-comp-balls-bins-pos`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w5-comp-balls-bins-pos/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Balls-into-Bins Max-Load Scale ln(n)/ln(ln n) > 0 for n ≥ 16. -/
noncomputable def lemma_w5_comp_balls_bins_pos_spec : Prop :=
  ∀ n : ℕ, 16 ≤ n → (0 : ℝ) < Real.log (n : ℝ) / Real.log (Real.log (n : ℝ))

theorem target_lemma : lemma_w5_comp_balls_bins_pos_spec := by
  intro n hn
  have h16 : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := lt_of_lt_of_le (by norm_num) h16
  have hlog : 1 < Real.log (n : ℝ) := (Real.lt_log_iff_exp_lt hp).2
    (lt_of_lt_of_le Real.exp_one_lt_three ((by norm_num : (3 : ℝ) ≤ 16).trans h16))
  exact div_pos (lt_trans zero_lt_one hlog) (Real.log_pos hlog)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

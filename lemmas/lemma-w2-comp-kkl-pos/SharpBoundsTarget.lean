import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w2_comp_kkl_pos_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w2_comp_kkl_pos_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w2-comp-kkl-pos`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w2-comp-kkl-pos/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Positivity of KKL Influence Threshold (log n)/n > 0 for n ≥ 2. -/
noncomputable def lemma_w2_comp_kkl_pos_spec : Prop :=
  ∀ n : ℕ, 2 ≤ n → (0 : ℝ) < Real.log (n : ℝ) / (n : ℝ)

theorem target_lemma : lemma_w2_comp_kkl_pos_spec := by
  intro n hn
  have h : (1:ℝ) < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
  exact div_pos (Real.log_pos h) (zero_lt_one.trans h)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

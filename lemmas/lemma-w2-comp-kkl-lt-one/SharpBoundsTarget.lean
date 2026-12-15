import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w2_comp_kkl_lt_one_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w2_comp_kkl_lt_one_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w2-comp-kkl-lt-one`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w2-comp-kkl-lt-one/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- KKL Influence Scale Bounded Above by 1: (log n)/n < 1 for n ≥ 1. -/
noncomputable def lemma_w2_comp_kkl_lt_one_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → Real.log (n : ℝ) / (n : ℝ) < 1

theorem target_lemma : lemma_w2_comp_kkl_lt_one_spec := by
  intro n hn
  have hp : 0 < (n:ℝ) := Nat.cast_pos.2 (by omega)
  apply (div_lt_iff₀ hp).2
  have hl := Real.log_le_sub_one_of_pos hp
  linarith only [hl]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

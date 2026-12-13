import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w4_comp_graham_monotone_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w4_comp_graham_monotone_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w4-comp-graham-monotone`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w4-comp-graham-monotone/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Graham Competitive Ratio 2 - 1/m Increases With Machine Count m. -/
noncomputable def lemma_w4_comp_graham_monotone_spec : Prop :=
  ∀ m : ℕ, 1 ≤ m → (2 : ℝ) - 1 / (m : ℝ) < 2 - 1 / ((m + 1 : ℕ) : ℝ)

theorem target_lemma : lemma_w4_comp_graham_monotone_spec := by
  intro m hm
  have hp : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hs : (m : ℝ) < ((m+1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self m
  exact sub_lt_sub_left (div_lt_div_of_pos_left zero_lt_one hp hs) 2

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

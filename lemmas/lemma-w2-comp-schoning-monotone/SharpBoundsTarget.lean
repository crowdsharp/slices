import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w2_comp_schoning_monotone_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w2_comp_schoning_monotone_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w2-comp-schoning-monotone`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w2-comp-schoning-monotone/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Schöning k-SAT Base 2 - 2/k Increases With Clause Width k. -/
noncomputable def lemma_w2_comp_schoning_monotone_spec : Prop :=
  ∀ k : ℕ, 1 ≤ k → (2 : ℝ) - 2 / (k : ℝ) < 2 - 2 / ((k + 1 : ℕ) : ℝ)

theorem target_lemma : lemma_w2_comp_schoning_monotone_spec := by
  intro k hk
  have hpos : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.succ_le_iff.mp hk)
  have hstep : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
  exact sub_lt_sub_left (div_lt_div_of_pos_left (by norm_num) hpos hstep) 2

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

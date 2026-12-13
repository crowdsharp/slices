import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w9_birthday_pos_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w9_birthday_pos_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-birthday-pos`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-birthday-pos/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Birthday Survival Positivity for k ≤ 365. -/
noncomputable def lemma_w9_birthday_pos_spec : Prop :=
  ∀ k : ℕ, k ≤ 365 → 0 < ∏ i ∈ Finset.range k, (1 - (i : ℝ) / 365)

theorem target_lemma : lemma_w9_birthday_pos_spec := by
  intro k hk
  apply Finset.prod_pos
  intro i hi
  have hiN : i < 365 := (Finset.mem_range.mp hi).trans_le hk
  have hiR : (i : ℝ) < 365 := by exact_mod_cast hiN
  linarith only [hiR]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

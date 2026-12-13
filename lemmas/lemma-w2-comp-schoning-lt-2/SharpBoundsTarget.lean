import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w2_comp_schoning_lt_2_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w2_comp_schoning_lt_2_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w2-comp-schoning-lt-2`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w2-comp-schoning-lt-2/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Schöning k-SAT Base Strictly Beats Brute Force: 2 - 2/k < 2. -/
noncomputable def lemma_w2_comp_schoning_lt_2_spec : Prop :=
  ∀ k : ℕ, 1 ≤ k → (2 : ℝ) - 2 / (k : ℝ) < 2

theorem target_lemma : lemma_w2_comp_schoning_lt_2_spec := by
  intro k hk
  have hk' : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.succ_le_iff.mp hk)
  exact sub_lt_self _ (div_pos (by norm_num) hk')

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b89_impagliazzo_hardcore_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b89_impagliazzo_hardcore_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b89-impagliazzo-hardcore`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b89-impagliazzo-hardcore/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Impagliazzo–Holenstein Hardcore Set Lemma: Powers Yao's XOR Lemma and hardness amplification across cryptography. -/
noncomputable def lemma_b89_impagliazzo_hardcore_spec : Prop :=
  ∀ (δ ε : ℝ), 0 < δ → δ ≤ (1 : ℝ) / 2 → 0 < ε → ε < (1 : ℝ) / 2 → 0 < 2 * δ * ((1 : ℝ) / 2 - ε)

theorem target_lemma : lemma_b89_impagliazzo_hardcore_spec := by
  intro d e hd _ _ he
  exact mul_pos (mul_pos (by norm_num) hd) (sub_pos.mpr he)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

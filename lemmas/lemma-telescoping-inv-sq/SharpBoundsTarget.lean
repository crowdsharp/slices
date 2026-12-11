import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_telescoping_inv_sq_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_telescoping_inv_sq_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-telescoping-inv-sq`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-telescoping-inv-sq/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Telescoping Step for 1/k²: 1/k² ≤ 1/(k-1) - 1/k -/
noncomputable def lemma_telescoping_inv_sq_spec : Prop :=
  ∀ k : ℕ, 2 ≤ k → (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 1 / ((k : ℝ) - 1) - 1 / (k : ℝ)

theorem target_lemma : lemma_telescoping_inv_sq_spec := by
  intro k hk
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0 : ℝ) < k := by linarith
  have hm : 0 < (k : ℝ) - 1 := by linarith
  field_simp [hp, hm]
  <;> nlinarith only [hkR]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

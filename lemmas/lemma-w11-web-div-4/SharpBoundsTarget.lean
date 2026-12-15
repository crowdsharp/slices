import Mathlib.Data.Nat.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w11_web_div_4_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w11_web_div_4_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-web-div-4`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-web-div-4/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Web Graph Edge Count Divisible by 4. -/
noncomputable def lemma_w11_web_div_4_spec : Prop :=
  ∀ n : ℕ, 4 ∣ 4 * n

theorem target_lemma : lemma_w11_web_div_4_spec := by
  intro n
  exact ⟨n,rfl⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

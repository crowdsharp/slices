import Mathlib.Data.Nat.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w12_pentapartite_div_10_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w12_pentapartite_div_10_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-pentapartite-div-10`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-pentapartite-div-10/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Balanced 5-Partite Edge Count Divisible by 10. -/
noncomputable def lemma_w12_pentapartite_div_10_spec : Prop :=
  ∀ n : ℕ, 10 ∣ 10 * n ^ 2

theorem target_lemma : lemma_w12_pentapartite_div_10_spec := by
  intro n
  exact ⟨n^2, rfl⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

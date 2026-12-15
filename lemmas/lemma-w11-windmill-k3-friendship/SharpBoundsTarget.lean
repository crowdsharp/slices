import Mathlib.Data.Nat.Choose.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w11_windmill_k3_friendship_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w11_windmill_k3_friendship_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w11-windmill-k3-friendship`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w11-windmill-k3-friendship/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Triangle Windmill Wd(3, n) Has 3n Edges. -/
noncomputable def lemma_w11_windmill_k3_friendship_spec : Prop :=
  ∀ n : ℕ, n * Nat.choose 3 2 = 3 * n

theorem target_lemma : lemma_w11_windmill_k3_friendship_spec := by
  intro n
  rw [show Nat.choose 3 2 = 3 by decide, Nat.mul_comm]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

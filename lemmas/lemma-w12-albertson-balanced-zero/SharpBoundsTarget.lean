import Mathlib.Data.Nat.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w12_albertson_balanced_zero_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w12_albertson_balanced_zero_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w12-albertson-balanced-zero`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w12-albertson-balanced-zero/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Balanced Complete Bipartite Graph Is Regular (irr = 0). -/
noncomputable def lemma_w12_albertson_balanced_zero_spec : Prop :=
  ∀ n : ℕ, n * n * (n - n) = 0

theorem target_lemma : lemma_w12_albertson_balanced_zero_spec := by
  intro n
  rw [Nat.sub_self, Nat.mul_zero]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

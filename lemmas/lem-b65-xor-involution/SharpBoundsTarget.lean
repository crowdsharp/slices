import Mathlib.Data.Bool.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lem_b65_xor_involution_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lem_b65_xor_involution_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lem-b65-xor-involution`) OR PR to https://github.com/crowdsharp/slices under lemmas/lem-b65-xor-involution/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Bitwise XOR Self-Inverse Lemma: xor (xor m k) k = m -/
noncomputable def lem_b65_xor_involution_spec : Prop :=
  ∀ m k : Bool, xor (xor m k) k = m

theorem target_lemma : lem_b65_xor_involution_spec := by
  intro m k
  cases m <;> cases k <;> rfl

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_hypercube_lap_tr2_pos_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_hypercube_lap_tr2_pos_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-hypercube-lap-tr2-pos`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-hypercube-lap-tr2-pos/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Hypercube Laplacian Squared Trace Lower Bound tr(L²) ≥ d² 2^d. -/
noncomputable def lemma_w6_hypercube_lap_tr2_pos_spec : Prop :=
  ∀ d : ℕ, d ^ 2 * 2 ^ d ≤ d * (d + 1) * 2 ^ d

theorem target_lemma : lemma_w6_hypercube_lap_tr2_pos_spec := by
  intro d
  rw [pow_two]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_succ _))

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

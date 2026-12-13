import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_hypercube_walk_ratio_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_hypercube_walk_ratio_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-hypercube-walk-ratio`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-hypercube-walk-ratio/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Hypercube 4-Walk vs Laplacian Ratio tr(A⁴) ≤ 3 tr(L²). -/
noncomputable def lemma_w6_hypercube_walk_ratio_spec : Prop :=
  ∀ d : ℕ, d * (3 * d - 2) * 2 ^ d ≤ 3 * (d * (d + 1) * 2 ^ d)

theorem target_lemma : lemma_w6_hypercube_walk_ratio_spec := by
  intro d
  calc
    _ ≤ d * (3 * (d + 1)) * 2 ^ d :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

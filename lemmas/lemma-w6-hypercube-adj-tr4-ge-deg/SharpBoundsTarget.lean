import Mathlib.Algebra.Group.Nat.Defs

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_hypercube_adj_tr4_ge_deg_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_hypercube_adj_tr4_ge_deg_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-hypercube-adj-tr4-ge-deg`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-hypercube-adj-tr4-ge-deg/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Hypercube 4-Walk Moment Lower Bound tr(A⁴) ≥ d² 2^d. -/
noncomputable def lemma_w6_hypercube_adj_tr4_ge_deg_spec : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ^ 2 * 2 ^ d ≤ d * (3 * d - 2) * 2 ^ d

theorem target_lemma : lemma_w6_hypercube_adj_tr4_ge_deg_spec := by
  intro d hd
  rw [show d ^ 2 = d * d by simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

import Mathlib.Data.Nat.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w2_graph_ringel_monotone_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w2_graph_ringel_monotone_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w2-graph-ringel-monotone`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w2-graph-ringel-monotone/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Monotonicity of Ringel–Youngs Genus Formula in n ≥ 3. -/
noncomputable def lemma_w2_graph_ringel_monotone_spec : Prop :=
  ∀ m n : ℕ, 3 ≤ m → m ≤ n → ((m - 3) * (m - 4) + 11) / 12 ≤ ((n - 3) * (n - 4) + 11) / 12

theorem target_lemma : lemma_w2_graph_ringel_monotone_spec := by
  intro m n _ hmn
  exact Nat.div_le_div_right (Nat.add_le_add_right
    (Nat.mul_le_mul (Nat.sub_le_sub_right hmn 3) (Nat.sub_le_sub_right hmn 4)) 11)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

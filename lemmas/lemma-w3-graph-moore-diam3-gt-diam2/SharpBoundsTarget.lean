import Mathlib.Tactic.Positivity.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w3_graph_moore_diam3_gt_diam2/ -/



namespace CrowdSharp.Lemmas

/-- Diameter-3 Moore Bound Strictly Exceeds Diameter-2 for d ≥ 2. -/
noncomputable def lemma_w3_graph_moore_diam3_gt_diam2_spec : Prop :=
  ∀ d : ℕ, 2 ≤ d → 1 + d + d * (d - 1) < 1 + d + d * (d - 1) + d * (d - 1) ^ 2

theorem target_lemma : lemma_w3_graph_moore_diam3_gt_diam2_spec := by
  intro d hd
  have hd0 : 0 < d := by omega
  have hd1 : 0 < d - 1 := by omega
  have hpos : 0 < d * (d - 1)^2 := Nat.mul_pos hd0 (pow_pos hd1 2)
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

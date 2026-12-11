import Mathlib.Data.Nat.Choose.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_w2_graph_kneser_petersen/ -/



namespace CrowdSharp.Lemmas

/-- Petersen Graph KG(5, 2) Has Lovász Chromatic Number 3. -/
noncomputable def lemma_w2_graph_kneser_petersen_spec : Prop :=
  5 - 2 * 2 + 2 = 3 ∧ Nat.choose 5 2 = 10

theorem target_lemma : lemma_w2_graph_kneser_petersen_spec := by
  unfold lemma_w2_graph_kneser_petersen_spec
  decide

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

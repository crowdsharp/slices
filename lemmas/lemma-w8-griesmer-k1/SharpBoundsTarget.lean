import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w8_griesmer_k1_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w8_griesmer_k1_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w8-griesmer-k1`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w8-griesmer-k1/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Dimension-1 Griesmer Identity g(1, d) = d. -/
noncomputable def lemma_w8_griesmer_k1_spec : Prop :=
  ∀ d : ℕ, ∑ i ∈ Finset.range 1, (d + 2 ^ i - 1) / 2 ^ i = d

theorem target_lemma : lemma_w8_griesmer_k1_spec := by
  intro d
  simp only [Finset.sum_range_one, pow_zero, Nat.add_sub_cancel, Nat.div_one]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

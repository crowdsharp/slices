import Mathlib.Data.Nat.Choose.Sum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_comb_hockey_stick_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_comb_hockey_stick_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-comb-hockey-stick`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-comb-hockey-stick/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Hockey-Stick Identity ∑_{i=0}^n C(i+k, k) = C(n+k+1, k+1). -/
noncomputable def lemma_comb_hockey_stick_spec : Prop :=
  ∀ n k : ℕ, ∑ i ∈ Finset.range (n + 1), Nat.choose (i + k) k = Nat.choose (n + k + 1) (k + 1)

theorem target_lemma : lemma_comb_hockey_stick_spec := by
  exact Nat.sum_range_add_choose

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

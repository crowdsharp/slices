import Mathlib.Data.Nat.Choose.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_comb_sidon_pair_bound_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_comb_sidon_pair_bound_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-comb-sidon-pair-bound`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-comb-sidon-pair-bound/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Sidon Set Pair-Counting Upper Bound C(|A|, 2) ≤ 2N. -/
noncomputable def lemma_comb_sidon_pair_bound_spec : Prop :=
  ∀ (k N : ℕ), k * (k - 1) ≤ 4 * N → Nat.choose k 2 ≤ 2 * N

theorem target_lemma : lemma_comb_sidon_pair_bound_spec := by
  intro k N h
  rw [Nat.choose_two_right]
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

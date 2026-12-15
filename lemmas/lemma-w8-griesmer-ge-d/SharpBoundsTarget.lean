import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w8_griesmer_ge_d_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w8_griesmer_ge_d_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w8-griesmer-ge-d`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w8-griesmer-ge-d/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Griesmer Bound Trivially Exceeds Distance g(k, d) ≥ d. -/
noncomputable def lemma_w8_griesmer_ge_d_spec : Prop :=
  ∀ k d : ℕ, 1 ≤ k → d ≤ ∑ i ∈ Finset.range k, (d + 2 ^ i - 1) / 2 ^ i

theorem target_lemma : lemma_w8_griesmer_ge_d_spec := by
  intro k d hk
  have h : (d + 2^0 - 1) / 2^0 ≤ ∑ i ∈ Finset.range k, (d + 2^i - 1) / 2^i :=
    Finset.single_le_sum (f := fun i : ℕ => (d + 2^i - 1) / 2^i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hk)
  simpa only [pow_zero, Nat.add_sub_cancel, Nat.div_one] using h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

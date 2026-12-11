import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b81_griesmer_residual_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b81_griesmer_residual_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b81-griesmer-residual`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b81-griesmer-residual/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Griesmer Residual-Code Minimum Length Bound: Sharp on extended Hamming and binary simplex codes. -/
noncomputable def lemma_b81_griesmer_residual_spec : Prop :=
  ∀ (k d : ℕ), 1 ≤ k → 1 ≤ d → d ≤ ∑ i ∈ Finset.range k, ((d + 2 ^ i - 1) / 2 ^ i)

theorem target_lemma : lemma_b81_griesmer_residual_spec := by
  intro k d hk hd
  have hz : 0 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
  have hs := Finset.single_le_sum
    (f := fun i : ℕ => (d+2^i-1)/2^i) (fun _ _ => Nat.zero_le _) hz
  simpa only [pow_zero,Nat.add_sub_cancel,Nat.div_one] using hs

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

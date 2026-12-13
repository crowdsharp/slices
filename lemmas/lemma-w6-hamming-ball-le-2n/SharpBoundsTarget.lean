import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_hamming_ball_le_2n_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_hamming_ball_le_2n_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-hamming-ball-le-2n`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-hamming-ball-le-2n/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Hamming Ball Volume Upper Bound V₂(n, t) ≤ 2^n. -/
noncomputable def lemma_w6_hamming_ball_le_2n_spec : Prop :=
  ∀ n t : ℕ, t ≤ n → ∑ j ∈ Finset.range (t + 1), Nat.choose n j ≤ 2 ^ n

theorem target_lemma : lemma_w6_hamming_ball_le_2n_spec := by
  intro n t ht
  rw [← Nat.sum_range_choose]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.succ_le_succ ht)) (fun _ _ _ => Nat.zero_le _)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

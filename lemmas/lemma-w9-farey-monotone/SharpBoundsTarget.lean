import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Totient

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w9_farey_monotone_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w9_farey_monotone_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-farey-monotone`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-farey-monotone/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Farey Sequence Length Monotonicity |F_N| ≤ |F_{N+1}|. -/
noncomputable def lemma_w9_farey_monotone_spec : Prop :=
  ∀ N : ℕ, 1 + ∑ k ∈ Finset.Icc 1 N, Nat.totient k ≤ 1 + ∑ k ∈ Finset.Icc 1 (N + 1), Nat.totient k

theorem target_lemma : lemma_w9_farey_monotone_spec := by
  intro N
  refine Nat.add_le_add_left (Finset.sum_le_sum_of_subset ?_) _
  intro k hk
  rw [Finset.mem_Icc] at hk ⊢
  exact ⟨hk.1, hk.2.trans (Nat.le_succ N)⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

import Mathlib.Data.Nat.Choose.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w10_split_le_complete_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w10_split_le_complete_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w10-split-le-complete`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w10-split-le-complete/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Complete Split Graph Subgraph of K_{k+m}. -/
noncomputable def lemma_w10_split_le_complete_spec : Prop :=
  ∀ k m : ℕ, Nat.choose k 2 + k * m ≤ Nat.choose (k + m) 2

theorem target_lemma : lemma_w10_split_le_complete_spec := by
  intro k m
  induction m with
  | zero => simpa only [Nat.mul_zero, Nat.add_zero] using (Nat.le_refl (Nat.choose k 2))
  | succ m ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, Nat.add_succ, Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm (k + m)]
    exact Nat.add_le_add ih (Nat.le_add_right k m)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w9_rm_r1_simplex_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w9_rm_r1_simplex_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-rm-r1-simplex`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-rm-r1-simplex/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- First-Order Reed–Muller Dimension k(1, m) = m + 1. -/
noncomputable def lemma_w9_rm_r1_simplex_spec : Prop :=
  ∀ m : ℕ, ∑ i ∈ Finset.range 2, Nat.choose m i = m + 1

theorem target_lemma : lemma_w9_rm_r1_simplex_spec := by
  intro m
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.choose_zero_right, Nat.choose_one_right]
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

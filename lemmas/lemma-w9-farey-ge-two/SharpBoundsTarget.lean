/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w9_farey_ge_two_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w9_farey_ge_two_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w9-farey-ge-two`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w9-farey-ge-two/ (exclude .lake/) -/

import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

namespace CrowdSharp.Lemmas

/-- Farey Sequence Non-Triviality |F_N| ≥ 2 for N ≥ 1. -/
noncomputable def lemma_w9_farey_ge_two_spec : Prop :=
  ∀ N : ℕ, 1 ≤ N → 2 ≤ 1 + ∑ k ∈ Finset.Icc 1 N, Nat.totient k

theorem target_lemma : lemma_w9_farey_ge_two_spec := by
  intro N hN
  have h := Finset.single_le_sum (f := Nat.totient) (fun _ _ => Nat.zero_le _)
    (Finset.mem_Icc.mpr ⟨le_rfl,hN⟩)
  rw [Nat.totient_one] at h
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

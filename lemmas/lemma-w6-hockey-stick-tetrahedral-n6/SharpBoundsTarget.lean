/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w6_hockey_stick_tetrahedral_n6_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w6_hockey_stick_tetrahedral_n6_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w6-hockey-stick-tetrahedral-n6`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w6-hockey-stick-tetrahedral-n6/ (exclude .lake/) -/

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Exact Tetrahedral Hockey-Stick Check at r = 2, n = 6: ∑_{k=0}^6 C(k, 2) = C(7, 3) = 35 (`lemma-w6-hockey-stick-tetrahedral-n6`):
    Verifies the r = 2 simplicial specialization summing triangular numbers to the 5th tetrahedral number 35. -/
def lemma_w6_hockey_stick_tetrahedral_n6_spec : Prop :=
  (∑ k ∈ Finset.range 7, Nat.choose k 2) = 35 ∧ Nat.choose 7 3 = 35

theorem target_lemma : lemma_w6_hockey_stick_tetrahedral_n6_spec := by
  unfold lemma_w6_hockey_stick_tetrahedral_n6_spec
  decide +kernel

#print axioms target_lemma

end CrowdSharp.Lemmas

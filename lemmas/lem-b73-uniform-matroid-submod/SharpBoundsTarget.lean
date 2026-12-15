import Mathlib.Data.Finset.Card
import Mathlib.Tactic.SplitIfs

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lem_b73_uniform_matroid_submod_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lem_b73_uniform_matroid_submod_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lem-b73-uniform-matroid-submod`) OR PR to https://github.com/crowdsharp/slices under lemmas/lem-b73-uniform-matroid-submod/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Uniform Matroid Rank Submodularity Lemma -/
noncomputable def lem_b73_uniform_matroid_submod_spec : Prop :=
  ∀ A B : Finset (Fin 4), min 2 (A ∪ B).card + min 2 (A ∩ B).card ≤ min 2 A.card + min 2 B.card

private theorem uniform_rank_submod (A B : Finset (Fin 4)) :
    min 2 (A ∪ B).card + min 2 (A ∩ B).card ≤ min 2 A.card + min 2 B.card := by
  have hu := Finset.card_union_add_card_inter A B
  have hA : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
  have hB : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  simp only [min_def]
  split_ifs <;> omega

theorem target_lemma : lem_b73_uniform_matroid_submod_spec := by
  exact uniform_rank_submod

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.SplitIfs

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ma/b73-matroid-uniform-submod/ (exclude .lake/) -/


namespace SharpBounds

/-- Uniform matroid `U_{2, 4}` rank submodularity: `r(A ∪ B) + r(A ∩ B) ≤ C * (r(A) + r(B))` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ A B : Finset (Fin 4),
    let r := fun S : Finset (Fin 4) => (min 2 S.card : ℝ)
    r (A ∪ B) + r (A ∩ B) ≤ C * (r A + r B)

private theorem uniform_rank_submod (A B : Finset (Fin 4)) :
    min 2 (A ∪ B).card + min 2 (A ∩ B).card ≤ min 2 A.card + min 2 B.card := by
  have hu := Finset.card_union_add_card_inter A B
  have hA : (A ∩ B).card ≤ A.card := Finset.card_le_card Finset.inter_subset_left
  have hB : (A ∩ B).card ≤ B.card := Finset.card_le_card Finset.inter_subset_right
  simp only [min_def]
  split_ifs <;> omega

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro A B
  dsimp
  rw [one_mul]
  exact_mod_cast uniform_rank_submod A B

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

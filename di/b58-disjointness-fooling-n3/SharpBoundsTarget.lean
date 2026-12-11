module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/di/b58-disjointness-fooling-n3/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for 3-Bit Set-Disjointness Fooling Set:
    existence of `≥ C` disjoint pairs `(A, B)` of subsets of `Fin 3` such that cross-pairs intersect (exact `8`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ F : Finset (Finset (Fin 3) × Finset (Fin 3)),
    C ≤ (F.card : ℝ) ∧
    (∀ p ∈ F, Disjoint p.1 p.2) ∧
    (∀ p ∈ F, ∀ q ∈ F, p ≠ q → ¬ Disjoint p.1 q.2 ∨ ¬ Disjoint q.1 p.2)

theorem target_bound : target_pred (8) := by
  unfold target_pred
  let F := (Finset.univ : Finset (Finset (Fin 3))).image (fun a => (a, aᶜ))
  have hinj : Function.Injective (fun a : Finset (Fin 3) => (a, aᶜ)) := fun _ _ h => congrArg Prod.fst h
  have hc : F.card = 8 := by
    norm_num [F, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
  refine ⟨F, by norm_num [hc], ?_, ?_⟩
  · intro p hp
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
    exact disjoint_compl_right
  · intro p hp q hq hpq
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hq
    by_cases h : Disjoint a bᶜ
    · right
      intro h'
      have hab : a ⊆ b := by
        intro i hi
        by_contra hn
        exact Finset.disjoint_left.mp h hi (Finset.mem_compl.mpr hn)
      have hba : b ⊆ a := by
        intro i hi
        by_contra hn
        exact Finset.disjoint_left.mp h' hi (Finset.mem_compl.mpr hn)
      exact hpq (congrArg (fun t : Finset (Fin 3) => (t, tᶜ)) (Finset.Subset.antisymm hab hba))
    · exact Or.inl h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Derangements.Finite
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/de/b57-derangement-d6-exact/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Derangement Count `!6 ≥ C` (fixed-point-free permutations of `Fin 6`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((Finset.univ.filter (fun σ : Equiv.Perm (Fin 6) => ∀ i : Fin 6, σ i ≠ i)).card : ℝ)

theorem target_bound : target_pred (265) := by
  unfold target_pred
  have h : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 6) => ∀ i : Fin 6, σ i ≠ i)).card = numDerangements 6 := by
    rw [← Fintype.card_coe, ← card_derangements_fin_eq_numDerangements]
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight (fun σ => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, derangements, Set.mem_setOf_eq])
  rw [h]
  norm_num [numDerangements_add_two]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

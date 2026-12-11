module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Derangements.Finite
public import Mathlib.Data.Finset.Card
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/de/b93-derangement-7/ (exclude .lake/) -/


namespace SharpBounds

/-- Derangement Count !7 ≥ C (Exact 1854) (Fixed-point-free permutations on 7 elements (!7 = 1854)). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((Finset.filter (fun σ : Equiv.Perm (Fin 7) => ∀ i : Fin 7, σ i ≠ i) Finset.univ).card : ℝ)

theorem target_bound : target_pred (1854) := by
  unfold target_pred
  let s := Finset.filter (fun σ : Equiv.Perm (Fin 7) => ∀ i : Fin 7, σ i ≠ i) Finset.univ
  have he : ↥s ≃ derangements (Fin 7) :=
    Equiv.subtypeEquivRight fun σ => by
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, derangements, Set.mem_setOf_eq]
  have hc : s.card = 1854 := calc
    _ = Fintype.card (↥s) := (Fintype.card_coe s).symm
    _ = Fintype.card (derangements (Fin 7)) := Fintype.card_congr he
    _ = numDerangements 7 := card_derangements_fin_eq_numDerangements
    _ = _ := by rfl
  change 1854 ≤ (s.card : ℝ)
  norm_num [hc]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

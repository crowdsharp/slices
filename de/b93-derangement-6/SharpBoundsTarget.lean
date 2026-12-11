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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/de/b93-derangement-6/ (exclude .lake/) -/


namespace SharpBounds

/-- Derangement Count !6 ≥ C (Exact 265) (Fixed-point-free permutations on 6 elements (!6 = 265)). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ ((Finset.filter (fun σ : Equiv.Perm (Fin 6) => ∀ i : Fin 6, σ i ≠ i) Finset.univ).card : ℝ)

theorem target_bound : target_pred (265) := by
  unfold target_pred
  let s := Finset.filter (fun σ : Equiv.Perm (Fin 6) => ∀ i : Fin 6, σ i ≠ i) Finset.univ
  have he : ↥s ≃ derangements (Fin 6) :=
    Equiv.subtypeEquivRight fun σ => by
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, derangements, Set.mem_setOf_eq]
  have hc : s.card = 265 := calc
    _ = Fintype.card (↥s) := (Fintype.card_coe s).symm
    _ = Fintype.card (derangements (Fin 6)) := Fintype.card_congr he
    _ = numDerangements 6 := card_derangements_fin_eq_numDerangements
    _ = _ := by rfl
  change 265 ≤ (s.card : ℝ)
  norm_num [hc]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

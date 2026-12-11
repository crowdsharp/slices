module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sp/b54-sperner-antichain-n5/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Sperner's Antichain Theorem on `Fin 5`:
    every antichain `F ⊆ Finset (Fin 5)` satisfies `|F| ≤ C` (exact `C(5, 2)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ F : Finset (Finset (Fin 5)),
    (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → A = B) → (F.card : ℝ) ≤ C

theorem target_bound : target_pred (10) := by
  unfold target_pred
  intro F H
  have anti : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin 5))) := by
    intro s hs t ht hne hst
    exact hne (H s hs t ht hst)
  have h := anti.sperner
  norm_num [Fintype.card_fin,Nat.choose] at h
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

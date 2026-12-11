module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SetFamily.LYM
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ly/b54-lym-inequality-const/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for the LYM Inequality:
    for every antichain `F` on `Fin n`, `∑_{A ∈ F} 1 / C(n, |A|) ≤ C` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    (∀ A ∈ F, ∀ B ∈ F, A ⊆ B → A = B) →
    (∑ A ∈ F, (1 : ℝ) / (Nat.choose n A.card : ℝ)) ≤ C

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro n F H
  have anti : IsAntichain (· ⊆ ·) (F : Set (Finset (Fin n))) := by
    intro s hs t ht hne hst
    exact hne (H s hs t ht hst)

  have h := Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose (𝕜 := ℝ) anti
  simpa only [Fintype.card_fin,one_div] using h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sp/b52-spencer-discrepancy-n4/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for 4×4 `{0,1}` Matrix Discrepancy:
    every 4 sets on `Fin 4` admit a `±1` coloring of discrepancy `≤ C` (exact `2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ A : Fin 4 → Finset (Fin 4),
    ∃ χ : Fin 4 → ℤ, (∀ j, χ j = 1 ∨ χ j = -1) ∧
      ∀ i : Fin 4, |(∑ j ∈ A i, χ j : ℝ)| ≤ C

theorem target_bound : target_pred (2) := by
  unfold target_pred
  intro A
  let chi (j : Fin 4) : ℤ := if j.val < 2 then 1 else -1
  refine ⟨chi, by decide, ?_⟩
  have h : ∀ S : Finset (Fin 4), |(∑ j ∈ S, chi j : ℤ)| ≤ (2:ℤ) := by decide
  intro i
  exact_mod_cast h (A i)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

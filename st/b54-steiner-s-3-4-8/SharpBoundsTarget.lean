module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Pi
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/st/b54-steiner-s-3-4-8/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Steiner System `S(3, 4, 8)`:
    existence of `≥ C` blocks of size `4` in `Fin 8` such that every `3`-subset lies in a unique block. -/
def target_pred (C : ℝ) : Prop :=
  ∃ B : Finset (Finset (Fin 8)),
    C ≤ (B.card : ℝ) ∧
    (∀ b ∈ B, b.card = 4) ∧
    ∀ T : Finset (Fin 8), T.card = 3 → ∃! b ∈ B, T ⊆ b

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (14) := by
  unfold target_pred
  let B : Finset (Finset (Fin 8)) := {{0, 1, 2, 3}, {0, 1, 4, 5}, {0, 1, 6, 7}, {0, 2, 4, 6}, {0, 2, 5, 7}, {0, 3, 4, 7}, {0, 3, 5, 6}, {1, 2, 4, 7}, {1, 2, 5, 6}, {1, 3, 4, 6}, {1, 3, 5, 7}, {2, 3, 4, 5}, {2, 3, 6, 7}, {4, 5, 6, 7}}
  have hc : B.card = 14 := by decide
  have htest : ∀ T : Finset (Fin 8), T.card = 3 → (B.filter (fun b => T ⊆ b)).card = 1 := by decide
  refine ⟨B, by norm_num [hc], by decide, ?_⟩
  intro T hT
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp (htest T hT)
  have hmem : b ∈ B.filter (fun b => T ⊆ b) := by rw [hb]; exact Finset.mem_singleton_self _
  refine ⟨b, Finset.mem_filter.mp hmem, ?_⟩
  intro u hu
  have hu' := Finset.mem_filter.mpr hu
  rw [hb] at hu'
  exact Finset.mem_singleton.mp hu'

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pr/b54-property-b-m3-exact/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Property B Upper Bound `m(3) ≤ C`:
    existence of a `3`-uniform hypergraph with `≤ C` edges that admits no 2-coloring without a monochromatic edge. -/
def target_pred (C : ℝ) : Prop :=
  ∃ (v : ℕ) (H : Finset (Finset (Fin v))),
    (H.card : ℝ) ≤ C ∧
    (∀ e ∈ H, e.card = 3) ∧
    ∀ col : Fin v → Bool, ∃ e ∈ H, (∀ x ∈ e, col x = true) ∨ (∀ x ∈ e, col x = false)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (7) := by
  unfold target_pred
  let B : Finset (Finset (Fin 7)) := {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}, {2, 4, 5}}
  have hc : B.card = 7 := by decide
  have htest : ∀ col : Fin 7 → Bool,
      (B.filter (fun e => (∀ x ∈ e, col x = true) ∨ (∀ x ∈ e, col x = false))).Nonempty := by decide
  refine ⟨7, B, by norm_num [hc], by decide, ?_⟩
  intro col
  obtain ⟨e,he⟩ := htest col
  exact ⟨e, Finset.mem_filter.mp he⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

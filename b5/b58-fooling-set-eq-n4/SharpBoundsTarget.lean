module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fo/b58-fooling-set-eq-n4/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Equality `EQ_4` Fooling-Set Lower Bound:
    existence of `≥ C` pairs `(x, y)` with `x = y` and `x1 ≠ y2 ∨ x2 ≠ y1` for distinct pairs (exact `16`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ F : Finset ((Fin 4 → Bool) × (Fin 4 → Bool)),
    C ≤ (F.card : ℝ) ∧
    (∀ p ∈ F, p.1 = p.2) ∧
    (∀ p ∈ F, ∀ q ∈ F, p ≠ q → p.1 ≠ q.2 ∨ q.1 ≠ p.2)

theorem target_bound : target_pred (16) := by
  unfold target_pred
  let f := (Finset.univ : Finset (Fin 4 → Bool)).diag
  have h (p) (hp : p ∈ f) : p.1 = p.2 := (Finset.mem_diag.mp hp).2
  refine ⟨f, ?_, h, ?_⟩
  · norm_num [f, Finset.diag_card, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  · intro p hp q hq hpq
    left
    intro he
    exact hpq (Prod.ext (he.trans (h q hq).symm) ((h p hp).symm.trans he))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

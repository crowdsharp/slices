module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.GCD
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pr/b102-prim-pyth-count-250/ (exclude .lake/) -/


namespace SharpBounds

/-- Primitive Pythagorean Triples With Hypotenuse ≤ 250 ≥ C (Exact 39) (Lehmer density checkpoint P(250) = 39 (vs 250/(2π) ≈ 39.79)). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ S : Finset (ℕ × ℕ × ℕ), (∀ t ∈ S, 1 ≤ t.1 ∧ t.1 < t.2.1 ∧ t.2.2 ≤ 250 ∧ Nat.Coprime t.1 t.2.1 ∧ t.1 ^ 2 + t.2.1 ^ 2 = t.2.2 ^ 2) ∧ C ≤ (S.card : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (39) := by
  unfold target_pred
  refine ⟨{(3,4,5), (5,12,13), (7,24,25), (8,15,17), (9,40,41), (11,60,61), (12,35,37), (13,84,85), (15,112,113), (16,63,65), (17,144,145), (19,180,181), (20,21,29), (20,99,101), (21,220,221), (24,143,145), (28,45,53), (28,195,197), (33,56,65), (36,77,85), (39,80,89), (44,117,125), (48,55,73), (51,140,149), (52,165,173), (57,176,185), (60,91,109), (60,221,229), (65,72,97), (84,187,205), (85,132,157), (88,105,137), (95,168,193), (104,153,185), (105,208,233), (119,120,169), (120,209,241), (133,156,205), (140,171,221)}, ?_, ?_⟩
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [Nat.Coprime]
  · have hc : ({(3,4,5), (5,12,13), (7,24,25), (8,15,17), (9,40,41), (11,60,61), (12,35,37), (13,84,85), (15,112,113), (16,63,65), (17,144,145), (19,180,181), (20,21,29), (20,99,101), (21,220,221), (24,143,145), (28,45,53), (28,195,197), (33,56,65), (36,77,85), (39,80,89), (44,117,125), (48,55,73), (51,140,149), (52,165,173), (57,176,185), (60,91,109), (60,221,229), (65,72,97), (84,187,205), (85,132,157), (88,105,137), (95,168,193), (104,153,185), (105,208,233), (119,120,169), (120,209,241), (133,156,205), (140,171,221)} : Finset (ℕ × ℕ × ℕ)).card = 39 := by decide
    rw [hc]
    norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

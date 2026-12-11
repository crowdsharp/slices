module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ya/b58-yao-minimax-2x2/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for 2×2 Zero-Sum Weak Minimax Duality:
    `max_p min_q p^T A q ≤ min_q max_p p^T A q + C` (exact `C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (p q : Fin 2 → ℝ),
    (∀ i, 0 ≤ p i) → (∑ i, p i) = 1 → (∀ j, 0 ≤ q j) → (∑ j, q j) = 1 →
    min (∑ i, p i * A i 0) (∑ i, p i * A i 1) ≤
      max (∑ j, A 0 j * q j) (∑ j, A 1 j * q j) + C

theorem target_bound : target_pred (0) := by
  unfold target_pred
  intro A p q hp hp' hq hq'
  simp only [Fin.sum_univ_two] at hp' hq'
  let a := p 0 * A 0 0 + p 1 * A 1 0
  let b := p 0 * A 0 1 + p 1 * A 1 1
  let c := A 0 0 * q 0 + A 0 1 * q 1
  let d := A 1 0 * q 0 + A 1 1 * q 1
  have hl := add_le_add (mul_le_mul_of_nonneg_left (min_le_left a b) (hq 0))
    (mul_le_mul_of_nonneg_left (min_le_right a b) (hq 1))
  have hr := add_le_add (mul_le_mul_of_nonneg_left (le_max_left c d) (hp 0))
    (mul_le_mul_of_nonneg_left (le_max_right c d) (hp 1))
  rw [← add_mul, hq', one_mul] at hl
  rw [← add_mul, hp', one_mul] at hr
  simp only [Fin.sum_univ_two, add_zero]
  calc
    min a b ≤ q 0 * a + q 1 * b := hl
    _ = p 0 * c + p 1 * d := by dsimp only [a, b, c, d]; ring
    _ ≤ max c d := hr

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

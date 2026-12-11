module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/vd/b56-vdw-permanent-n2/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Van der Waerden Permanent Lower Bound (`n = 2`):
    every `2×2` doubly stochastic matrix `A` satisfies `C ≤ ∑_{σ : Equiv.Perm (Fin 2)} ∏ i, A i (σ i)`
    (exact `2! / 2^2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ A : Matrix (Fin 2) (Fin 2) ℝ,
    (∀ i j, 0 ≤ A i j) →
    (∀ i, (∑ j : Fin 2, A i j) = 1) →
    (∀ j, (∑ i : Fin 2, A i j) = 1) →
    C ≤ ∑ σ : Equiv.Perm (Fin 2), ∏ i : Fin 2, A i (σ i)

theorem target_bound : target_pred (1 / 2) := by
  unfold target_pred
  intro A nn rows cols

  let e : Equiv.Perm (Fin 2) := Equiv.refl _
  let s : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have hne : e ≠ s := by decide

  have r0 := rows 0
  have r1 := rows 1
  have c0 := cols 0
  simp only [Fin.sum_univ_two] at r0 r1 c0
  have h10 : A 1 0 = A 0 1 := by linarith only [r0,c0]
  have h11 : A 1 1 = A 0 0 := by linarith only [r0,r1,h10]

  have hU : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {e,s} := by decide
  rw [hU, Finset.sum_pair hne]
  simp only [Fin.prod_univ_two, e, s, Equiv.refl_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [h10,h11]
  nlinarith only [r0, sq_nonneg (A 0 0 - A 0 1), congrArg (fun z : ℝ => z^2) r0]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

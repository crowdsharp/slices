module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/bi/b56-birkhoff-2x2-decomp/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Birkhoff–von Neumann Decomposition (`n = 2`):
    every `2×2` doubly stochastic matrix is a convex combination of at most `C` permutation matrices. -/
def target_pred (C : ℝ) : Prop :=
  ∀ A : Matrix (Fin 2) (Fin 2) ℝ,
    (∀ i j, 0 ≤ A i j) →
    (∀ i, (∑ j : Fin 2, A i j) = 1) →
    (∀ j, (∑ i : Fin 2, A i j) = 1) →
    ∃ (S : Finset (Equiv.Perm (Fin 2))) (w : Equiv.Perm (Fin 2) → ℝ),
      (S.card : ℝ) ≤ C ∧ (∀ σ ∈ S, 0 ≤ w σ) ∧ (∑ σ ∈ S, w σ) = 1 ∧
      ∀ i j : Fin 2, A i j = ∑ σ ∈ S, if σ i = j then w σ else 0

theorem target_bound : target_pred (2) := by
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

  let w : Equiv.Perm (Fin 2) → ℝ := fun p => if p = e then A 0 0 else A 0 1
  have we : w e = A 0 0 := if_pos rfl
  have ws : w s = A 0 1 := if_neg hne.symm
  refine ⟨{e,s}, w, ?_, ?_, ?_, ?_⟩
  · rw [show ({e,s} : Finset (Equiv.Perm (Fin 2))).card = 2 by decide]
    norm_num
  · intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · rw [we]
      exact nn 0 0
    · rw [ws]
      exact nn 0 1
  · rwa [Finset.sum_pair hne, we, ws]
  · intro i j
    rw [Finset.sum_pair hne, we, ws]
    fin_cases i <;> fin_cases j <;>
      norm_num [e, s, Equiv.swap_apply_left, Equiv.swap_apply_right, h10, h11]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

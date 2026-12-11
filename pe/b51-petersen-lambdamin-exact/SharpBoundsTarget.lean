module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pe/b51-petersen-lambdamin-exact/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for a `3`-regular `10`-vertex graph with smallest eigenvalue `λ_min ≥ C`:
    existence of a symmetric loopless `3`-regular graph `adj` on `Fin 10` such that every `x` satisfies
    `C · ∑ (x u)² ≤ ∑ u, ∑ v, (if adj u v then x u * x v else 0)`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ adj : Fin 10 → Fin 10 → Bool,
    (∀ u : Fin 10, adj u u = false) ∧
    (∀ u v : Fin 10, adj u v = adj v u) ∧
    (∀ u : Fin 10, (Finset.univ.filter (fun v : Fin 10 => adj u v = true)).card = 3) ∧
    ∀ x : Fin 10 → ℝ,
      C * (∑ u : Fin 10, (x u) ^ 2) ≤
        ∑ u : Fin 10, ∑ v : Fin 10, if adj u v = true then x u * x v else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (-2) := by
  unfold target_pred
  let masks : Fin 10 → ℕ := ![896, 608, 336, 176, 524, 266, 134, 73, 37, 19]
  let adj (i j : Fin 10) := (masks i).testBit j.val
  refine ⟨adj, by decide, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro i
    fin_cases i <;> decide
  · intro x
    let C : ℝ := (-2 : ℝ)
    let N := ∑ i : Fin 10, (x i) ^ 2
    let T := ∑ i : Fin 10, x i
    let A := (∑ u : Fin 10, ∑ v : Fin 10, if adj u v = true then x u * x v else 0)
    have hN : N = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2 + x 8 ^ 2 + x 9 ^ 2 := by
      simp only [N, Fin.sum_univ_succ, Fin.sum_univ_zero]
      change (x 0 ^ 2 + (x 1 ^ 2 + (x 2 ^ 2 + (x 3 ^ 2 + (x 4 ^ 2 + (x 5 ^ 2 + (x 6 ^ 2 + (x 7 ^ 2 + (x 8 ^ 2 + (x 9 ^ 2 + (0))))))))))) = _
      ring
    have hT : T = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 := by
      simp only [T, Fin.sum_univ_succ, Fin.sum_univ_zero]
      change (x 0 + (x 1 + (x 2 + (x 3 + (x 4 + (x 5 + (x 6 + (x 7 + (x 8 + (x 9 + (0))))))))))) = _
      ring
    have hA : A = (((0 + (0 + (0 + (0 + (0 + (0 + (0 + (x 0 * x 7 + (x 0 * x 8 + (x 0 * x 9 + (0))))))))))) + ((0 + (0 + (0 + (0 + (0 + (x 1 * x 5 + (x 1 * x 6 + (0 + (0 + (x 1 * x 9 + (0))))))))))) + ((0 + (0 + (0 + (0 + (x 2 * x 4 + (0 + (x 2 * x 6 + (0 + (x 2 * x 8 + (0 + (0))))))))))) + ((0 + (0 + (0 + (0 + (x 3 * x 4 + (x 3 * x 5 + (0 + (x 3 * x 7 + (0 + (0 + (0))))))))))) + ((0 + (0 + (x 4 * x 2 + (x 4 * x 3 + (0 + (0 + (0 + (0 + (0 + (x 4 * x 9 + (0))))))))))) + ((0 + (x 5 * x 1 + (0 + (x 5 * x 3 + (0 + (0 + (0 + (0 + (x 5 * x 8 + (0 + (0))))))))))) + ((0 + (x 6 * x 1 + (x 6 * x 2 + (0 + (0 + (0 + (0 + (x 6 * x 7 + (0 + (0 + (0))))))))))) + ((x 7 * x 0 + (0 + (0 + (x 7 * x 3 + (0 + (0 + (x 7 * x 6 + (0 + (0 + (0 + (0))))))))))) + ((x 8 * x 0 + (0 + (x 8 * x 2 + (0 + (0 + (x 8 * x 5 + (0 + (0 + (0 + (0 + (0))))))))))) + ((x 9 * x 0 + (x 9 * x 1 + (0 + (0 + (x 9 * x 4 + (0 + (0 + (0 + (0 + (0 + (0))))))))))) + (0)))))))))))) := by
      simp only [A, Fin.sum_univ_succ, Fin.sum_univ_zero]
      simp (disch := decide) only [if_pos, if_neg]
      try rfl
    have certificate : A - C * N = (2 : ℝ) * ((1 : ℝ) * x 0 + (1 / 2 : ℝ) * x 7 + (1 / 2 : ℝ) * x 8 + (1 / 2 : ℝ) * x 9) ^ 2 +
        (2 : ℝ) * ((1 : ℝ) * x 1 + (1 / 2 : ℝ) * x 5 + (1 / 2 : ℝ) * x 6 + (1 / 2 : ℝ) * x 9) ^ 2 +
        (2 : ℝ) * ((1 : ℝ) * x 2 + (1 / 2 : ℝ) * x 4 + (1 / 2 : ℝ) * x 6 + (1 / 2 : ℝ) * x 8) ^ 2 +
        (2 : ℝ) * ((1 : ℝ) * x 3 + (1 / 2 : ℝ) * x 4 + (1 / 2 : ℝ) * x 5 + (1 / 2 : ℝ) * x 7) ^ 2 +
        (1 : ℝ) * ((1 : ℝ) * x 4 + (-1 / 2 : ℝ) * x 5 + (-1 / 2 : ℝ) * x 6 + (-1 / 2 : ℝ) * x 7 + (-1 / 2 : ℝ) * x 8 + (1 : ℝ) * x 9) ^ 2 +
        (3 / 4 : ℝ) * ((1 : ℝ) * x 5 + (-1 : ℝ) * x 6 + (-1 : ℝ) * x 7 + (1 : ℝ) * x 8) ^ 2 := by
      rw [hN, hA] <;> dsimp only [C] <;> ring
    have h : 0 ≤ A - C * N := certificate.symm ▸ (by positivity)
    change C * N ≤ A
    linarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

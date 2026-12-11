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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pe/b51-petersen-spectral-gap/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Laplacian algebraic connectivity `λ_2(L) ≥ C` of a `3`-regular `10`-vertex graph:
    for every mean-zero `x`, `C · ∑ (x u)² ≤ (1/2) ∑ u, ∑ v, (if adj u v then (x u - x v)² else 0)`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ adj : Fin 10 → Fin 10 → Bool,
    (∀ u : Fin 10, adj u u = false) ∧
    (∀ u v : Fin 10, adj u v = adj v u) ∧
    (∀ u : Fin 10, (Finset.univ.filter (fun v : Fin 10 => adj u v = true)).card = 3) ∧
    ∀ x : Fin 10 → ℝ, (∑ u : Fin 10, x u) = 0 →
      C * (∑ u : Fin 10, (x u) ^ 2) ≤
        (1 / 2 : ℝ) * ∑ u : Fin 10, ∑ v : Fin 10, if adj u v = true then (x u - x v) ^ 2 else 0

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (2) := by
  unfold target_pred
  let masks : Fin 10 → ℕ := ![896, 608, 336, 176, 524, 266, 134, 73, 37, 19]
  let adj (i j : Fin 10) := (masks i).testBit j.val
  refine ⟨adj, by decide, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · intro i
    fin_cases i <;> decide
  · intro x hmean
    let C : ℝ := (2 : ℝ)
    let N := ∑ i : Fin 10, (x i) ^ 2
    let T := ∑ i : Fin 10, x i
    let A := (1/2 : ℝ) * (∑ u : Fin 10, ∑ v : Fin 10, if adj u v = true then (x u - x v) ^ 2 else 0)
    have hN : N = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2 + x 5 ^ 2 + x 6 ^ 2 + x 7 ^ 2 + x 8 ^ 2 + x 9 ^ 2 := by
      simp only [N, Fin.sum_univ_succ, Fin.sum_univ_zero]
      change (x 0 ^ 2 + (x 1 ^ 2 + (x 2 ^ 2 + (x 3 ^ 2 + (x 4 ^ 2 + (x 5 ^ 2 + (x 6 ^ 2 + (x 7 ^ 2 + (x 8 ^ 2 + (x 9 ^ 2 + (0))))))))))) = _
      ring
    have hT : T = x 0 + x 1 + x 2 + x 3 + x 4 + x 5 + x 6 + x 7 + x 8 + x 9 := by
      simp only [T, Fin.sum_univ_succ, Fin.sum_univ_zero]
      change (x 0 + (x 1 + (x 2 + (x 3 + (x 4 + (x 5 + (x 6 + (x 7 + (x 8 + (x 9 + (0))))))))))) = _
      ring
    have hA : A = (1/2 : ℝ) * (((0 + (0 + (0 + (0 + (0 + (0 + (0 + ((x 0 - x 7) ^ 2 + ((x 0 - x 8) ^ 2 + ((x 0 - x 9) ^ 2 + (0))))))))))) + ((0 + (0 + (0 + (0 + (0 + ((x 1 - x 5) ^ 2 + ((x 1 - x 6) ^ 2 + (0 + (0 + ((x 1 - x 9) ^ 2 + (0))))))))))) + ((0 + (0 + (0 + (0 + ((x 2 - x 4) ^ 2 + (0 + ((x 2 - x 6) ^ 2 + (0 + ((x 2 - x 8) ^ 2 + (0 + (0))))))))))) + ((0 + (0 + (0 + (0 + ((x 3 - x 4) ^ 2 + ((x 3 - x 5) ^ 2 + (0 + ((x 3 - x 7) ^ 2 + (0 + (0 + (0))))))))))) + ((0 + (0 + ((x 4 - x 2) ^ 2 + ((x 4 - x 3) ^ 2 + (0 + (0 + (0 + (0 + (0 + ((x 4 - x 9) ^ 2 + (0))))))))))) + ((0 + ((x 5 - x 1) ^ 2 + (0 + ((x 5 - x 3) ^ 2 + (0 + (0 + (0 + (0 + ((x 5 - x 8) ^ 2 + (0 + (0))))))))))) + ((0 + ((x 6 - x 1) ^ 2 + ((x 6 - x 2) ^ 2 + (0 + (0 + (0 + (0 + ((x 6 - x 7) ^ 2 + (0 + (0 + (0))))))))))) + (((x 7 - x 0) ^ 2 + (0 + (0 + ((x 7 - x 3) ^ 2 + (0 + (0 + ((x 7 - x 6) ^ 2 + (0 + (0 + (0 + (0))))))))))) + (((x 8 - x 0) ^ 2 + (0 + ((x 8 - x 2) ^ 2 + (0 + (0 + ((x 8 - x 5) ^ 2 + (0 + (0 + (0 + (0 + (0))))))))))) + (((x 9 - x 0) ^ 2 + ((x 9 - x 1) ^ 2 + (0 + (0 + ((x 9 - x 4) ^ 2 + (0 + (0 + (0 + (0 + (0 + (0))))))))))) + (0)))))))))))) := by
      simp only [A, Fin.sum_univ_succ, Fin.sum_univ_zero]
      simp (disch := decide) only [if_pos, if_neg]
      try rfl
    have certificate : A - C * N + (1 / 5 : ℝ) * T ^ 2 = (6 / 5 : ℝ) * ((1 : ℝ) * x 0 + (1 / 6 : ℝ) * x 1 + (1 / 6 : ℝ) * x 2 + (1 / 6 : ℝ) * x 3 + (1 / 6 : ℝ) * x 4 + (1 / 6 : ℝ) * x 5 + (1 / 6 : ℝ) * x 6 + (-2 / 3 : ℝ) * x 7 + (-2 / 3 : ℝ) * x 8 + (-2 / 3 : ℝ) * x 9) ^ 2 +
        (7 / 6 : ℝ) * ((1 : ℝ) * x 1 + (1 / 7 : ℝ) * x 2 + (1 / 7 : ℝ) * x 3 + (1 / 7 : ℝ) * x 4 + (-5 / 7 : ℝ) * x 5 + (-5 / 7 : ℝ) * x 6 + (2 / 7 : ℝ) * x 7 + (2 / 7 : ℝ) * x 8 + (-4 / 7 : ℝ) * x 9) ^ 2 +
        (8 / 7 : ℝ) * ((1 : ℝ) * x 2 + (1 / 8 : ℝ) * x 3 + (-3 / 4 : ℝ) * x 4 + (1 / 4 : ℝ) * x 5 + (-5 / 8 : ℝ) * x 6 + (1 / 4 : ℝ) * x 7 + (-5 / 8 : ℝ) * x 8 + (3 / 8 : ℝ) * x 9) ^ 2 +
        (9 / 8 : ℝ) * ((1 : ℝ) * x 3 + (-2 / 3 : ℝ) * x 4 + (-2 / 3 : ℝ) * x 5 + (1 / 3 : ℝ) * x 6 + (-2 / 3 : ℝ) * x 7 + (1 / 3 : ℝ) * x 8 + (1 / 3 : ℝ) * x 9) ^ 2 := by
      rw [hN, hT, hA] <;> dsimp only [C] <;> ring
    have h : 0 ≤ A - C * N + (1 / 5 : ℝ) * T ^ 2 := certificate.symm ▸ (by positivity)
    change T = 0 at hmean
    rw [hmean] at h
    change C * N ≤ A
    linarith only [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

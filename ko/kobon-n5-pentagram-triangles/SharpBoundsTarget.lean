import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Push

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.KobonN5PentagramTrianglesBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : KobonN5PentagramTrianglesBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ko/kobon-n5-pentagram-triangles/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Kobon n = 5 Lines Exact Maximum Non-Overlapping Triangles (K(5) = C = 5 on the Regular Pentagram, Matching Tamura ⌊5·3/3⌋ = 5!) (`kobon-n5-pentagram-triangles`):
    Exact maximum number C = 5 of non-overlapping triangular faces formed by 5 straight lines in R^2. -/
def KobonN5PentagramTrianglesBound (C : ℝ) : Prop :=
  C ≤ 5 ∧
  ∃ (K : ℕ) (a b c : Fin 5 → ℝ) (tri : Fin K → Fin 3 → Fin 5) (inPt : Fin K → Fin 2 → ℝ),
    C ≤ (K : ℝ) ∧
    (∀ i : Fin 5, a i ≠ 0 ∨ b i ≠ 0) ∧
    (∀ r : Fin K, ∀ k : Fin 5, a k * inPt r 0 + b k * inPt r 1 + c k ≠ 0) ∧
    (∀ r₁ r₂ : Fin K, r₁ ≠ r₂ →
      ∃ k : Fin 5, (0 < a k * inPt r₁ 0 + b k * inPt r₁ 1 + c k) ≠ (0 < a k * inPt r₂ 0 + b k * inPt r₂ 1 + c k)) ∧
    (∀ r : Fin K,
      Function.Injective (tri r) ∧
      (∀ dx dy : ℝ, (dx ≠ 0 ∨ dy ≠ 0) →
        ∃ u : Fin 3,
          (a (tri r u) * dx + b (tri r u) * dy) *
          (a (tri r u) * inPt r 0 + b (tri r u) * inPt r 1 + c (tri r u)) < 0) ∧
      (∀ x y : ℝ,
        (∀ u : Fin 3,
          0 < (a (tri r u) * x + b (tri r u) * y + c (tri r u)) *
              (a (tri r u) * inPt r 0 + b (tri r u) * inPt r 1 + c (tri r u))) →
        ∀ k : Fin 5,
          0 < (a k * x + b k * y + c k) * (a k * inPt r 0 + b k * inPt r 1 + c k)))

theorem target_bound : KobonN5PentagramTrianglesBound (5) := by
  let a : Fin 5 → ℝ := ![10,3,-8,-8,3]
  let b : Fin 5 → ℝ := ![0,10,6,-6,-10]
  let c : Fin 5 → ℝ := fun _ => -10
  let tri : Fin 5 → Fin 3 → Fin 5 := ![![0,1,2],![0,1,4],![0,3,4],![1,2,3],![2,3,4]]
  let p : Fin 5 → Fin 2 → ℝ :=
    ![![1/2,8/5],![9/5,0],![1/2,-8/5],![-7/5,1],![-7/5,-1]]
  let mark : Fin 5 → Fin 5 := ![1,0,4,2,3]
  refine ⟨le_rfl, 5, a,b,c,tri,p, by norm_num, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num [a,b,Matrix.cons_val_zero,Matrix.cons_val_succ]
  · intro r k
    fin_cases r <;> fin_cases k <;> norm_num [a,b,c,p,Matrix.cons_val_zero,Matrix.cons_val_succ]
  · intro r s h
    refine ⟨mark r, ?_⟩
    fin_cases r <;> fin_cases s
    all_goals first | exact False.elim (h rfl) | norm_num [mark,a,b,c,p,Matrix.cons_val_zero,Matrix.cons_val_succ]
  · intro r
    refine ⟨?_, ?_, ?_⟩
    · have ht : ∀ r (i j : Fin 3), tri r i = tri r j → i = j := by decide
      exact ht r
    · intro dx dy hdir
      by_contra! h
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      fin_cases r
      all_goals
        norm_num [tri,a,b,c,p,Matrix.cons_val_zero,Matrix.cons_val_succ] at h0 h1 h2
        have hx : dx = 0 := by linarith only [h0,h1,h2]
        have hy : dy = 0 := by linarith only [h0,h1,h2]
        exact (hdir.resolve_left (not_not_intro hx)) hy
    · intro x y h k
      have h0 := h 0
      have h1 := h 1
      have h2 := h 2
      fin_cases r <;> fin_cases k
      all_goals
        norm_num [tri,a,b,c,p,Matrix.cons_val_zero,Matrix.cons_val_succ] at h0 h1 h2 ⊢
        linarith only [h0,h1,h2]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

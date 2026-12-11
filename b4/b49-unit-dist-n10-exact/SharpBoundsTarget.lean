/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/un/b49-unit-dist-n10-exact/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Erdős unit-distance count `u(10) ≥ C`:
    existence of `10` distinct points in `ℝ²` determining at least `C` unit-distance unordered pairs. -/
def target_pred (C : ℝ) : Prop :=
  ∃ (P : Fin 10 → ℝ × ℝ) (E : Finset (Fin 10 × Fin 10)),
    Function.Injective P ∧
    C ≤ (E.card : ℝ) ∧
    ∀ e ∈ E, e.1.1 < e.2.1 ∧
      ((P e.1).1 - (P e.2).1) ^ 2 + ((P e.1).2 - (P e.2).2) ^ 2 = 1

theorem target_bound : target_pred 20 := by
  let r := Real.sqrt 3
  have hr : r^2 = 3 := Real.sq_sqrt (by norm_num)
  have hr₀ : 0 ≤ r := Real.sqrt_nonneg _
  have hr₁ : 1 < r := by nlinarith only [hr, hr₀]
  have hr₂ : r < 2 := by nlinarith only [hr, hr₀]
  let P : Fin 10 → ℝ × ℝ := ![(0, 0), (0, 1), (-r/2, 1/2), (1, 0), (1, 1), (1-r/2, 1/2), (1/2, r/2), (1/2, 1+r/2), (1/2-r/2, 1/2+r/2), (1/2, -r/2)]
  let E : Finset (Fin 10 × Fin 10) := {(0,1), (0,2), (0,3), (0,6), (1,2), (1,4), (1,7), (2,5), (2,8), (3,4), (3,5), (3,6), (4,5), (4,7), (5,8), (6,7), (6,8), (7,8), (0,9), (3,9)}
  have hE : E.card = 20 := by decide
  refine ⟨P, E, ?_, by rw [hE]; norm_num, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp [P] at h ⊢ <;> linarith only [h, hr₁, hr₂]
  · intro e he
    simp only [E, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      constructor <;> norm_num [P] <;> ring_nf <;> norm_num [hr]

#print axioms target_bound

end SharpBounds

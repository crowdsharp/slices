import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Pow

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_harborth_k4_explicit_integer_drawing_17/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Harborth's Optimal Integer-Edge Planar K₄ Theorem: Vertices (0,0), (16,0), (8,15), and Interior (8,6) Form a Non-Crossing Planar K₄ With All 6 Integer Lengths (16, 17, 17, 10, 10, 9)! (`lemma-harborth-k4-explicit-integer-drawing-17`): Verifies the celebrated minimal integer-distance planar straight-line drawing of K₄: outer triangle (0,0)–(16,0)–(8,15) of sides (16, 17, 17) containing interior vertex (8, 6) = (3/10)(0,0) + (3/10)(16,0) + (2/5)(8,15) > 0 at exact distances (10, 10, 9)! -/
def lemma_harborth_k4_explicit_integer_drawing_17_spec : Prop :=
  let p : Fin 4 → Fin 2 → ℝ := fun i =>
    match i.val with
    | 0 => ![0, 0]
    | 1 => ![16, 0]
    | 2 => ![8, 15]
    | _ => ![8, 6]
  ((3 / 10 : ℝ) * p 0 0 + (3 / 10 : ℝ) * p 1 0 + (2 / 5 : ℝ) * p 2 0 = p 3 0) ∧
  ((3 / 10 : ℝ) * p 0 1 + (3 / 10 : ℝ) * p 1 1 + (2 / 5 : ℝ) * p 2 1 = p 3 1) ∧
  (∀ i j : Fin 4, i ≠ j →
    ∃ d : ℕ, 1 ≤ d ∧ d ≤ 17 ∧ ((p i 0 - p j 0) ^ 2) + ((p i 1 - p j 1) ^ 2) = ((d : ℝ) ^ 2))

theorem target_lemma : lemma_harborth_k4_explicit_integer_drawing_17_spec := by
  refine ⟨?_, ?_, ?_⟩
  · norm_num [Matrix.cons_val_zero, Matrix.cons_val_succ]
  · norm_num [Matrix.cons_val_zero, Matrix.cons_val_succ]
  · intro i j h
    let d : Fin 4 → Fin 4 → ℕ :=
      ![![0,16,17,10], ![16,0,17,10], ![17,17,0,9], ![10,10,9,0]]
    refine ⟨d i j, ?_, ?_, ?_⟩
    all_goals fin_cases i <;> fin_cases j
    all_goals first | exact False.elim (h rfl) | norm_num [d, Matrix.cons_val_zero, Matrix.cons_val_succ]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/wa/b61-waring-g2-four-squares-100/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Lagrange's four-square theorem (`g(2) ≤ C`, exact `C = 4`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ k : ℕ, (k : ℝ) ≤ C ∧ ∀ n : ℕ, n ≤ 100 → ∃ f : Fin k → ℕ, (∑ i : Fin k, (f i) ^ 2) = n

theorem target_bound : target_pred 4 := by
  refine ⟨4, by norm_num, ?_⟩
  intro n _
  obtain ⟨a, b, c, d, h⟩ := Nat.sum_four_squares n
  refine ⟨![a, b, c, d], ?_⟩
  simpa [Fin.sum_univ_four] using h

#print axioms target_bound

end SharpBounds

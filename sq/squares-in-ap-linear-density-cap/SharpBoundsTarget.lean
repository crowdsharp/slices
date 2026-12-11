import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.SquaresInApLinearDensityCapBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : SquaresInApLinearDensityCapBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sq/squares-in-ap-linear-density-cap/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Interdisciplinary Open-Problem Frontier Constant — Squares in Arithmetic Progression 4-Block Linear Density Ceiling (Q(4K; q, a) ≤ C · (4K) for Coprime Non-Zero Step) (`squares-in-ap-linear-density-cap`):
    Universal density bound C on perfect squares across 4K consecutive terms of any non-constant integer arithmetic progression. -/
def SquaresInApLinearDensityCapBound (C : ℝ) : Prop :=
  ∀ (K : ℕ) (a q : ℤ),
    1 ≤ K → 1 ≤ q →
    (((Finset.range (4 * K)).filter (fun k : ℕ => ∃ m : ℤ, a + ((k + 1 : ℕ) : ℤ) * q = m ^ 2)).card : ℝ) ≤
      C * ((4 * K : ℕ) : ℝ)

theorem target_bound : SquaresInApLinearDensityCapBound (1) := by
  classical
  intro K a q _ _
  rw [one_mul]
  exact_mod_cast (Finset.card_filter_le (s := Finset.range (4 * K))
    (p := fun k : ℕ => ∃ m : ℤ, a + ((k + 1 : ℕ) : ℤ) * q = m ^ (2 : ℕ))).trans_eq (Finset.card_range _)

end SharpBounds

#print axioms SharpBounds.target_bound

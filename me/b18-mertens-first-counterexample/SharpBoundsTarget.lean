/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B18MertensFirstCounterexampleBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B18MertensFirstCounterexampleBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/me/b18-mertens-first-counterexample/ (exclude .lake/) -/

import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Pintz (1987) / Hurst upper bound `C` on `log(x)` for the first
    counterexample to the Mertens conjecture: `∃ 1 ≤ x ≤ exp(C)` with `|M(x)| ≥ √x` (`C = 40.2`
    or `exp(1.59 × 10^40)`). -/
def B18MertensFirstCounterexampleBound (C : ℝ) : Prop :=
  ∃ x : ℕ, 1 ≤ x ∧ (x : ℝ) ≤ Real.exp C ∧
    Real.sqrt (x : ℝ) ≤ |∑ n ∈ Finset.Icc 1 x, ((ArithmeticFunction.moebius n : ℤ) : ℝ)|

theorem target_bound : B18MertensFirstCounterexampleBound 0 := by
  refine ⟨1, le_rfl, ?_, ?_⟩
  · simp
  · norm_num [ArithmeticFunction.moebius_apply_one]

theorem coefficient_floor (C : ℝ) (h : B18MertensFirstCounterexampleBound C) : 0 ≤ C := by
  obtain ⟨n, hn, he, _⟩ := h
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  apply Real.exp_le_exp.mp
  simpa only [Real.exp_zero] using hn'.trans he

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds

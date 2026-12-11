/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_elkies_hall_5234_cube_square_gap_17/ -/

import Mathlib.Data.Int.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Elkies–Danilov Small Square–Cube Gap Witness (5234³ − 378661² = −17, Refuting |x³ − y²| ≥ √x) (`lemma-elkies-hall-5234-cube-square-gap-17`): Verifies 5234³ − 378661² = −17 (ratio 17 / √5234 ≈ 0.23498 < 1/4), disproving Marshall Hall's original 1971 guess C = 1 and explaining why Weak Hall x^{1/2 − ε} is the canonical formulation. -/
def lemma_elkies_hall_5234_cube_square_gap_17_spec : Prop :=
  ((5234 : ℤ) ^ 3 - (378661 : ℤ) ^ 2 = -17) ∧ (17 * 17 * 16 < (5234 : ℕ))

theorem target_lemma : lemma_elkies_hall_5234_cube_square_gap_17_spec := by
  norm_num [lemma_elkies_hall_5234_cube_square_gap_17_spec]

#print axioms target_lemma

end CrowdSharp.Lemmas
